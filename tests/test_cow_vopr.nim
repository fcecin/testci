## Deterministic Seeded Power-Loss & Fault-Injection State-Machine Oracle (VOPR).
##
## Inspired by FoundationDB / TigerBeetle VOPR:
##   1. Models an inode-accurate POSIX/NTFS virtual crash disk (`CrashDisk`) fed
##      by `-d:cowFaultHooks` (`FsTraceHook`), separating durable file data
##      (`ffSync`), durable directory entries (`ffFsyncDir`), positional re-dirty
##      writes (`osPwriteAll`), and Linux `fsyncgate` page-cache eviction on
##      injected `ffSync` `EIO`.
##   2. Injects randomized `ENOSPC`/`EIO` faults across `ffCreate`, `ffWrite`,
##      torn partial writes (`FsPartialWriteHook`), `ffSync`, `ffFsyncDir`,
##      `ffTruncate`, `ffRename`, and `ffUnlink`.
##   3. Drives two full randomized state-machine oracles:
##      - **Volume + Collection[T] + VolumeTx + CoW + Quota + Replication**
##      - **SegmentStore + ZoneMap + Incarnation Reuse + fsyncgate Recovery**
##   4. Periodically synthesizes 5 brutal power-cut images (pure durable drop,
##      prefix cut, mid-write byte tear / zero-fill, out-of-order dirty subset,
##      and live page-cache cut), reopens from scratch, verifies bit-for-bit
##      oracle equivalence, and chains continued writes across consecutive power
##      cuts (testing multi-generation recovery).
##
## Tune depth via environment variables:
##   COW_VOPR_SEED=<uint64>  (run a single exact seed for instant reproduction)
##   COW_VOPR_SEEDS=<int>    (number of seeds per oracle; default 3 for fast CI)
##   COW_VOPR_OPS=<int>      (randomized ops per seed; default 220 for fast CI)

import std/[algorithm, os, sets, strutils, tables, unittest]
import ../cow
import ../cow/private/fsops

# --- Deterministic PRNG (SplitMix64) -----------------------------------------

type
  VoprRng = object
    state: uint64

func initRng(seed: uint64): VoprRng =
  VoprRng(state: seed xor 0x9E3779B97F4A7C15'u64)

func nextU64(r: var VoprRng): uint64 {.inline.} =
  r.state += 0x9E3779B97F4A7C15'u64
  var z = r.state
  z = (z xor (z shr 30)) * 0xBF58476D1CE4E5B9'u64
  z = (z xor (z shr 27)) * 0x94D049BB133111EB'u64
  z xor (z shr 31)

func nextInt(r: var VoprRng, bound: int): int {.inline.} =
  if bound <= 1:
    return 0
  int(r.nextU64() mod uint64(bound))

func chance(r: var VoprRng, num, den: int): bool {.inline.} =
  r.nextInt(den) < num

proc voprBaseTempDir(): string =
  when defined(linux):
    if dirExists("/dev/shm"):
      return "/dev/shm"
  getTempDir()

# --- Inode-Accurate POSIX/NTFS Power-Loss Virtual Crash Disk -----------------

type
  InodeOpKind = enum
    ikAppend
    ikPwrite
    ikTruncate

  InodeOp = object
    kind: InodeOpKind
    offset: int64
    data: seq[byte]

  InodeState = object
    live: seq[byte]
    durable: seq[byte]
    dirtyOps: seq[InodeOp]
    evictedStart: int64    ## Start of un-redirtied range evicted by fsync EIO.
    evictedEnd: int64      ## End of un-redirtied range (> evictedStart means active).

  DirOpKind = enum
    dkCreate
    dkRename
    dkUnlink

  DirOp = object
    kind: DirOpKind
    name: string
    dst: string
    ino: int64

  CrashDisk = object
    targetDir: string
    nextIno: int64
    dirEntries: Table[string, int64]
    durableDirEntries: Table[string, int64]
    inodes: Table[int64, InodeState]
    pendingDirOps: seq[DirOp]
    traceLog: seq[string]

proc relOf(targetDir, p: string): string {.gcsafe.} =
  if targetDir.len > 0 and p.len > targetDir.len and
      p[0 ..< targetDir.len] == targetDir:
    var s = p[targetDir.len .. ^1]
    while s.len > 0 and s[0] in {'/', '\\'}:
      s = s[1 .. ^1]
    return s
  extractFilename(p)

proc applyInodeOp(buf: var seq[byte], op: InodeOp, tearAt = -1, zeroFill = false) =
  case op.kind
  of ikAppend:
    if tearAt > 0 and tearAt < op.data.len:
      # Physical sector accuracy: if tearing at offset 0 inside the 20-byte
      # file header with zero-fill (ext4 data=writeback unwritten Sector 0),
      # Sector 0 (all 512 bytes / whole write) is unwritten 0x00 — hardware
      # never writes 18 random bytes of a 20-byte header and zero-fills bytes 18..N.
      if zeroFill and buf.len == 0 and tearAt < 20:
        let oldLen = buf.len
        buf.setLen(oldLen + op.data.len)
      else:
        buf.add(op.data[0 ..< tearAt])
        if zeroFill:
          let pad = op.data.len - tearAt
          let oldLen = buf.len
          buf.setLen(oldLen + pad)
    elif op.data.len > 0:
      buf.add(op.data)
  of ikPwrite:
    let off = int(max(0'i64, op.offset))
    let n = if tearAt > 0 and tearAt < op.data.len: tearAt else: op.data.len
    let needLen = off + n
    if needLen > buf.len:
      buf.setLen(needLen)
    if n > 0:
      copyMem(addr buf[off], unsafeAddr op.data[0], n)
  of ikTruncate:
    let sz = int(max(0'i64, op.offset))
    if sz < buf.len:
      buf.setLen(sz)
    elif sz > buf.len:
      buf.setLen(sz)

proc resetCrashDisk(cd: var CrashDisk, dir: string) =
  cd.targetDir = dir
  cd.nextIno = 1'i64
  cd.dirEntries = initTable[string, int64]()
  cd.durableDirEntries = initTable[string, int64]()
  cd.inodes = initTable[int64, InodeState]()
  cd.pendingDirOps.setLen(0)
  cd.traceLog.setLen(0)
  if dirExists(dir):
    for kind, p in walkDir(dir):
      if kind != pcFile:
        continue
      let name = extractFilename(p)
      if name.len == 0 or name == ".lock":
        continue
      let rawStr = readFile(p)
      var bytes = newSeq[byte](rawStr.len)
      if rawStr.len > 0:
        copyMem(addr bytes[0], unsafeAddr rawStr[0], rawStr.len)
      let ino = cd.nextIno
      inc cd.nextIno
      cd.dirEntries[name] = ino
      cd.durableDirEntries[name] = ino
      cd.inodes[ino] = InodeState(live: bytes, durable: bytes)

proc onDiskTrace(
    cd: var CrashDisk,
    op: FsFaultOp,
    path: string,
    data: openArray[byte],
    extra: string,
    arg: int64,
) {.raises: [].} =
  try:
    if cd.targetDir.len == 0:
      return
    if not (path.len >= cd.targetDir.len and path[0 ..< cd.targetDir.len] == cd.targetDir):
      return
    let rel = relOf(cd.targetDir, path)
    if rel == ".lock":
      return
    if cd.traceLog.len >= 256:
      cd.traceLog.delete(0)
    cd.traceLog.add($op & "(" & rel & (if extra.len > 0: "->" & relOf(cd.targetDir, extra) else: "") & ",arg=" & $arg & ",len=" & $data.len & ")")

    case op
    of ffCreate:
      let mode = OsOpenMode(arg)
      if mode == omWriteTruncCreate:
        let ino = cd.nextIno
        inc cd.nextIno
        cd.dirEntries[rel] = ino
        cd.inodes[ino] = InodeState()
        cd.pendingDirOps.add(DirOp(kind: dkCreate, name: rel, ino: ino))
      else:
        if rel notin cd.dirEntries:
          let ino = cd.nextIno
          inc cd.nextIno
          cd.dirEntries[rel] = ino
          cd.inodes[ino] = InodeState()
          cd.pendingDirOps.add(DirOp(kind: dkCreate, name: rel, ino: ino))
    of ffWrite:
      if rel notin cd.dirEntries:
        let ino = cd.nextIno
        inc cd.nextIno
        cd.dirEntries[rel] = ino
        cd.inodes[ino] = InodeState()
        cd.pendingDirOps.add(DirOp(kind: dkCreate, name: rel, ino: ino))
      let ino = cd.dirEntries[rel]
      var iop: InodeOp
      if extra == "pwrite":
        iop = InodeOp(kind: ikPwrite, offset: arg, data: @data)
        let writeEnd = arg + int64(data.len)
        if cd.inodes[ino].evictedEnd > cd.inodes[ino].evictedStart:
          if arg <= cd.inodes[ino].evictedStart and writeEnd >= cd.inodes[ino].evictedEnd:
            cd.inodes[ino].evictedStart = 0'i64
            cd.inodes[ino].evictedEnd = 0'i64
          elif arg <= cd.inodes[ino].evictedStart and writeEnd > cd.inodes[ino].evictedStart:
            cd.inodes[ino].evictedStart = writeEnd
      else:
        iop = InodeOp(kind: ikAppend, data: @data)
      applyInodeOp(cd.inodes[ino].live, iop)
      cd.inodes[ino].dirtyOps.add(iop)
    of ffTruncate:
      if rel in cd.dirEntries:
        let ino = cd.dirEntries[rel]
        let iop = InodeOp(kind: ikTruncate, offset: arg)
        applyInodeOp(cd.inodes[ino].live, iop)
        cd.inodes[ino].dirtyOps.add(iop)
        if cd.inodes[ino].evictedEnd > cd.inodes[ino].evictedStart:
          if arg <= cd.inodes[ino].evictedStart:
            cd.inodes[ino].evictedStart = 0'i64
            cd.inodes[ino].evictedEnd = 0'i64
          elif arg < cd.inodes[ino].evictedEnd:
            cd.inodes[ino].evictedEnd = arg
    of ffSync:
      if rel in cd.dirEntries:
        let ino = cd.dirEntries[rel]
        if cd.inodes[ino].evictedEnd > cd.inodes[ino].evictedStart:
          # Linux fsyncgate amnesia: blind fsync() after EIO fails to flush
          # evicted range [evictedStart ..< evictedEnd) until explicitly re-dirtied!
          let keepLen = min(int(cd.inodes[ino].evictedStart), cd.inodes[ino].live.len)
          cd.inodes[ino].durable.setLen(keepLen)
          cd.inodes[ino].dirtyOps.setLen(0)
        else:
          cd.inodes[ino].durable = cd.inodes[ino].live
          cd.inodes[ino].dirtyOps.setLen(0)
    of ffRename:
      let dstRel = relOf(cd.targetDir, extra)
      if rel in cd.dirEntries:
        let ino = cd.dirEntries[rel]
        cd.dirEntries[dstRel] = ino
        cd.dirEntries.del(rel)
        cd.pendingDirOps.add(DirOp(kind: dkRename, name: rel, dst: dstRel, ino: ino))
    of ffUnlink:
      if rel in cd.dirEntries:
        cd.dirEntries.del(rel)
        cd.pendingDirOps.add(DirOp(kind: dkUnlink, name: rel))
    of ffFsyncDir:
      cd.durableDirEntries = cd.dirEntries
      cd.pendingDirOps.setLen(0)
  except CatchableError:
    discard

proc onFsyncEio(cd: var CrashDisk, path: string) {.raises: [].} =
  try:
    if cd.targetDir.len == 0:
      return
    if not (path.len >= cd.targetDir.len and path[0 ..< cd.targetDir.len] == cd.targetDir):
      return
    let rel = relOf(cd.targetDir, path)
    if rel in cd.dirEntries:
      let ino = cd.dirEntries[rel]
      if cd.inodes[ino].dirtyOps.len > 0 and cd.inodes[ino].live.len > cd.inodes[ino].durable.len:
        cd.inodes[ino].evictedStart = int64(cd.inodes[ino].durable.len)
        cd.inodes[ino].evictedEnd = int64(cd.inodes[ino].live.len)
  except CatchableError:
    discard

proc synthesizePowerCut(
    cd: CrashDisk, rng: var VoprRng, mode: int
): Table[string, seq[byte]] =
  ## Synthesizes a legal POSIX/NTFS post-power-cut filesystem image:
  ##   mode 0: clean durable baseline (all un-fsynced writes & dir ops dropped)
  ##   mode 1: random prefix of un-fsynced dir ops + per-inode dirty ops
  ##   mode 2: mid-write byte tear (truncated or zero-filled tail on dirty write)
  ##   mode 3: out-of-order dirty subset (ext4 data=writeback / disk reordering)
  ##   mode 4: live page cache (abrupt SIGKILL — all completed syscalls present)
  result = initTable[string, seq[byte]]()
  if mode == 4:
    for name, ino in cd.dirEntries.pairs:
      if ino in cd.inodes:
        result[name] = cd.inodes[ino].live
    return

  var dirs = cd.durableDirEntries
  if mode in {1, 2}:
    let k = if cd.pendingDirOps.len > 0: rng.nextInt(cd.pendingDirOps.len + 1) else: 0
    for i in 0 ..< k:
      let d = cd.pendingDirOps[i]
      case d.kind
      of dkCreate:
        dirs[d.name] = d.ino
      of dkRename:
        dirs[d.dst] = d.ino
        dirs.del(d.name)
      of dkUnlink:
        dirs.del(d.name)
  elif mode == 3:
    for d in cd.pendingDirOps:
      if rng.chance(1, 2):
        case d.kind
        of dkCreate:
          dirs[d.name] = d.ino
        of dkRename:
          # Only apply rename if target inode exists in table
          if d.ino in cd.inodes:
            dirs[d.dst] = d.ino
            if d.name in dirs and dirs[d.name] == d.ino:
              dirs.del(d.name)
        of dkUnlink:
          dirs.del(d.name)

  for name, ino in dirs.pairs:
    if ino notin cd.inodes:
      continue
    let st = cd.inodes[ino]
    var buf = st.durable
    if mode == 0 or st.dirtyOps.len == 0:
      result[name] = buf
      continue
    if st.evictedEnd > st.evictedStart and rng.chance(2, 3):
      # Simulate kernel having dropped evicted dirty pages before power loss
      result[name] = buf
      continue
    if mode == 1:
      let take = rng.nextInt(st.dirtyOps.len + 1)
      for j in 0 ..< take:
        applyInodeOp(buf, st.dirtyOps[j])
    elif mode == 2:
      let tearIdx = rng.nextInt(st.dirtyOps.len)
      for j in 0 ..< tearIdx:
        applyInodeOp(buf, st.dirtyOps[j])
      let op = st.dirtyOps[tearIdx]
      if op.kind in {ikAppend, ikPwrite} and op.data.len > 1:
        let cut = 1 + rng.nextInt(op.data.len - 1)
        applyInodeOp(buf, op, tearAt = cut, zeroFill = rng.chance(1, 3))
      else:
        applyInodeOp(buf, op)
    else:
      # Mode 3: arbitrary cross-file directory-op reordering (ext4/XFS/APFS)
      # combined with ordered per-file prefix + optional mid-write byte tear
      # (accurate POSIX ext4 data=ordered / APFS / NTFS semantics: writes
      # within one file never teleport backward over earlier writes to offset 0).
      let take = rng.nextInt(st.dirtyOps.len + 1)
      for j in 0 ..< take:
        let op = st.dirtyOps[j]
        if j == take - 1 and op.kind in {ikAppend, ikPwrite} and op.data.len > 1 and rng.chance(1, 2):
          let cut = 1 + rng.nextInt(op.data.len - 1)
          applyInodeOp(buf, op, tearAt = cut, zeroFill = rng.chance(1, 2))
        else:
          applyInodeOp(buf, op)
    result[name] = buf

proc materializeImage(dir: string, files: Table[string, seq[byte]]) =
  if dirExists(dir):
    removeDir(dir)
  createDir(dir)
  for name, bytes in files.pairs:
    if name.len == 0 or name == ".lock":
      continue
    var s = newString(bytes.len)
    if bytes.len > 0:
      copyMem(addr s[0], unsafeAddr bytes[0], bytes.len)
    writeFile(dir / name, s)

# --- Global Hook Bridge (Single-Threaded Seed-Deterministic Execution) -------

type
  VoprFaultCfg = object
    active: bool
    rng: VoprRng
    failPct: int        ## 0..100 probability of full syscall failure
    partialPct: int     ## 0..100 probability of torn partial write
    lastFaultOp: string
    faultCount: int
    lastSyncFailed: bool
    lastTruncFailed: bool
    walFrameWrittenThisStep: bool
    segDatWrittenThisStep: bool
    rollbackSyncFailed: bool

var
  gDisk: CrashDisk
  gFault: VoprFaultCfg

proc voprTraceHook(
    op: FsFaultOp, path: string, data: openArray[byte], extra: string, arg: int64
) {.gcsafe, raises: [].} =
  {.cast(gcsafe).}:
    if op == ffWrite and gDisk.targetDir.len > 0 and
        path.len >= gDisk.targetDir.len and path[0 ..< gDisk.targetDir.len] == gDisk.targetDir:
      let rel = relOf(gDisk.targetDir, path)
      if rel == "wal.cow":
        gFault.walFrameWrittenThisStep = true
      elif rel.endsWith(".dat"):
        gFault.segDatWrittenThisStep = true
    gDisk.onDiskTrace(op, path, data, extra, arg)

proc voprFaultHook(
    op: FsFaultOp, path: string, extra: string, arg: int64
): Result[void, CowError] {.gcsafe, raises: [].} =
  {.cast(gcsafe).}:
    if not gFault.active or gDisk.targetDir.len == 0:
      return ok()
    if not (path.len >= gDisk.targetDir.len and path[0 ..< gDisk.targetDir.len] == gDisk.targetDir):
      return ok()
    let rel = relOf(gDisk.targetDir, path)
    if rel == ".lock":
      return ok()
    if gFault.failPct > 0 and gFault.rng.chance(gFault.failPct, 100):
      inc gFault.faultCount
      let kind = if op in {ffCreate, ffWrite} and gFault.rng.chance(1, 2): cowFull else: cowIo
      gFault.lastFaultOp = $op & "(" & rel & "," & $kind & ")"
      if op == ffSync:
        if gFault.lastSyncFailed:
          gFault.rollbackSyncFailed = true
        gFault.lastSyncFailed = true
        gDisk.onFsyncEio(path)
      elif op == ffTruncate:
        gFault.lastTruncFailed = true
      return err(cowErr(kind, "vopr injected " & gFault.lastFaultOp))
  ok()

proc voprPartialWriteHook(path: string, totalLen: int): int {.gcsafe, raises: [].} =
  {.cast(gcsafe).}:
    if not gFault.active or gDisk.targetDir.len == 0 or totalLen <= 1:
      return 0
    if not (path.len >= gDisk.targetDir.len and path[0 ..< gDisk.targetDir.len] == gDisk.targetDir):
      return 0
    let rel = relOf(gDisk.targetDir, path)
    if rel == ".lock":
      return 0
    if gFault.partialPct > 0 and gFault.rng.chance(gFault.partialPct, 100):
      inc gFault.faultCount
      let k = 1 + gFault.rng.nextInt(totalLen - 1)
      let isIo = gFault.rng.chance(1, 2)
      gFault.lastFaultOp = "partialWrite(" & rel & "," & $k & "/" & $totalLen & ")"
      return if isIo: -k else: k
  0

proc clearVoprHooks() =
  setFsFaultHook(nil)
  setFsTraceHook(nil)
  setFsPartialWriteHook(nil)
  gFault.active = false

proc installVoprHooks(dir: string, seed: uint64, failPct, partialPct: int) =
  gDisk.resetCrashDisk(dir)
  gFault = VoprFaultCfg(
    active: true,
    rng: initRng(seed xor 0xCAFEBABE12345678'u64),
    failPct: failPct,
    partialPct: partialPct,
  )
  setFsTraceHook(voprTraceHook)
  setFsFaultHook(voprFaultHook)
  setFsPartialWriteHook(voprPartialWriteHook)

# --- Oracle #1: Volume + Collection[T] + VolumeTx + CoW + Quota + Replication

type
  VoprItem = object
    group: string
    tags: seq[string]
    score: int64
    note: string

proc voprIndexes(): seq[IndexDef[VoprItem]] =
  @[
    indexDef[VoprItem]("by_group", func(x: VoprItem): seq[string] = @[x.group]),
    indexDef[VoprItem]("by_tag", func(x: VoprItem): seq[string] = x.tags),
  ]

const BankTotal = 10_000'i64

proc readFullKv(v: Volume): Table[string, seq[byte]] =
  result = initTable[string, seq[byte]]()
  for k in v.keys():
    let r = v.readBytes(k)
    doAssert r.isOk, "readBytes failed on live key `" & k & "`: " & $r.error
    result[k] = r.value

proc kvEqual(a, b: Table[string, seq[byte]]): bool =
  if a.len != b.len:
    return false
  for k, v in a.pairs:
    if k notin b or b[k] != v:
      return false
  true

proc checkBankAndCollection(v: Volume, col: Collection[VoprItem], ctx: string) =
  if v.exists("bank:a"):
    let a = readVal[int64](v, "bank:a")
    let b = readVal[int64](v, "bank:b")
    doAssert a.isOk and b.isOk, ctx & ": bank read failed"
    doAssert a.value + b.value == BankTotal,
      ctx & ": bank conservation torn! a=" & $a.value & " b=" & $b.value
  let vr = col.verifyCollection()
  doAssert vr.isOk, ctx & ": Collection.verifyCollection failed: " & $vr.error

proc makePayload(rng: var VoprRng, maxLen = 512): seq[byte] =
  let n = rng.nextInt(maxLen + 1)
  result = newSeq[byte](n)
  for i in 0 ..< n:
    result[i] = byte(rng.nextU64() and 0xFF'u64)

proc runVolumeVoprSeed(seed: uint64, numOps: int, rootDir: string) =
  var rng = initRng(seed)
  let syncOnWrite = rng.chance(1, 2)
  let useQuota = rng.chance(1, 2)
  let maxBytes = if useQuota: 64'u64 * 1024'u64 else: 0'u64
  let autoCompact = if rng.chance(1, 2): 8 * 1024 else: 0
  let failPct = 4 + rng.nextInt(12)     # 4%..15% syscall fault rate
  let partialPct = 3 + rng.nextInt(8)   # 3%..10% torn partial write rate

  var gen = 0
  var activeDir = rootDir / ("vol_s" & $seed & "_g" & $gen)
  if dirExists(activeDir): removeDir(activeDir)
  createDir(activeDir)

  var history: seq[string]
  template logOp(msg: string) =
    if history.len >= 120:
      history.delete(0)
    history.add(msg)

  template failVopr(msg: string) =
    stderr.writeLine("!!! VOLUME VOPR FAILURE seed=" & $seed & " gen=" & $gen & " !!!")
    stderr.writeLine("Reason: " & msg)
    stderr.writeLine("Recent ops:")
    for h in history: stderr.writeLine("  " & h)
    stderr.writeLine("Recent fs trace:")
    for t in gDisk.traceLog: stderr.writeLine("  " & t)
    doAssert false, msg

  var v = openVolume(
    dir = activeDir,
    createDir = true,
    syncOnWrite = syncOnWrite,
    maxBytes = maxBytes,
    autoCompactWalBytes = autoCompact,
    autoCompactWalRatio = 0,
  ).get()
  var col = openCollection[VoprItem](v, "items", indexes = voprIndexes()).get()
  var follower = openVolume().get()
  var followerSeq = 0'u64

  # Seed bank invariant with faults off so initial state is clean & synced
  block:
    var b: WriteBatch
    var aBuf, bBuf: array[8, byte]
    var aVal = BankTotal div 2
    var bVal = BankTotal - aVal
    copyMem(addr aBuf[0], addr aVal, 8)
    copyMem(addr bBuf[0], addr bVal, 8)
    b.put("bank:a", aBuf)
    b.put("bank:b", bBuf)
    v.commit(b, flushNow = true, sync = true).get()

  var pinnedSnaps: seq[SnapId]
  var liveKv = readFullKv(v)
  # Admissible atomic disk states keyed by seqNo: a crash may legally recover
  # ANY seqNo >= minDurableSeq whose KV matches one of admissible[seqNo]
  # (or is in ambiguousSeqs due to double I/O fault during WAL-before-RAM rollback).
  var admissible = initTable[uint64, seq[Table[string, seq[byte]]]]()
  var ambiguousSeqs = initHashSet[uint64]()
  proc recordAdmissible(seqNo: uint64, kv: Table[string, seq[byte]]) =
    if seqNo notin admissible:
      admissible[seqNo] = @[kv]
    else:
      for existing in admissible[seqNo]:
        if kvEqual(existing, kv):
          return
      admissible[seqNo].add(kv)

  var minDurableSeq = v.stats().durableFrameSeq
  recordAdmissible(v.stats().writtenFrameSeq, liveKv)

  installVoprHooks(activeDir, seed, failPct, partialPct)

  defer:
    clearVoprHooks()
    for s in pinnedSnaps:
      discard v.releaseSnapshot(s)
    v.close()
    follower.close()

  let rawKeys = ["raw:k0", "raw:k1", "raw:k2", "raw:k3", "raw:k4", "raw:k5", "raw:k6", "raw:k7"]
  let groups = ["g0", "g1", "g2", "g3"]
  let tagPool = ["t0", "t1", "t2", "t3", "t4"]
  let pks = ["p0", "p1", "p2", "p3", "p4", "p5", "p6", "p7", "p8", "p9"]

  for step in 0 ..< numOps:
    gFault.lastFaultOp = ""
    gFault.lastSyncFailed = false
    gFault.lastTruncFailed = false
    gFault.walFrameWrittenThisStep = false
    gFault.rollbackSyncFailed = false
    let prevKv = liveKv
    # States are keyed by the frame that holds them (`writtenFrameSeq`);
    # `durableFrameSeq` only advances when `fsync` succeeds.
    let prevSeq = v.stats().writtenFrameSeq
    let opChoice = rng.nextInt(100)
    template walRollbackIncomplete(): bool =
      gFault.walFrameWrittenThisStep and (gFault.lastSyncFailed or gFault.lastTruncFailed or gFault.rollbackSyncFailed)

    if opChoice < 18:
      # 1. Raw put
      let k = rawKeys[rng.nextInt(rawKeys.len)]
      let payload = makePayload(rng, 400)
      var candKv = prevKv
      candKv[k] = payload
      let r = v.put(k, payload)
      logOp("step=" & $step & " put(" & k & ",len=" & $payload.len & ") -> " & (if r.isOk: "ok" else: $r.error.kind) & " fault=" & gFault.lastFaultOp)
      if r.isOk:
        liveKv = candKv
        let curSeq = v.stats().writtenFrameSeq
        if syncOnWrite:
          recordAdmissible(curSeq, liveKv)
          minDurableSeq = max(minDurableSeq, curSeq)
      else:
        # WAL-before-RAM: failed put MUST NOT mutate live RAM!
        if not kvEqual(readFullKv(v), prevKv):
          failVopr("failed put mutated live RAM!")
        if syncOnWrite and walRollbackIncomplete():
          recordAdmissible(prevSeq + 1'u64, candKv)

    elif opChoice < 28:
      # 2. Raw patch (CoW if snapshot pinned!)
      let k = rawKeys[rng.nextInt(rawKeys.len)]
      if k in prevKv and prevKv[k].len > 0:
        let off = rng.nextInt(prevKv[k].len)
        let patchData = makePayload(rng, min(64, prevKv[k].len - off))
        if patchData.len > 0:
          var candKv = prevKv
          var nv = candKv[k]
          for j in 0 ..< patchData.len:
            nv[off + j] = patchData[j]
          candKv[k] = nv
          let r = v.patch(k, off, patchData)
          logOp("step=" & $step & " patch(" & k & ",off=" & $off & ",len=" & $patchData.len & ") -> " & (if r.isOk: "ok" else: $r.error.kind))
          if r.isOk:
            liveKv = candKv
            let curSeq = v.stats().writtenFrameSeq
            if syncOnWrite:
              recordAdmissible(curSeq, liveKv)
              minDurableSeq = max(minDurableSeq, curSeq)
          else:
            if not kvEqual(readFullKv(v), prevKv):
              failVopr("failed patch mutated live RAM!")
            if syncOnWrite and walRollbackIncomplete():
              recordAdmissible(prevSeq + 1'u64, candKv)

    elif opChoice < 36:
      # 3. CoW clone
      let src = rawKeys[rng.nextInt(rawKeys.len)]
      let dst = rawKeys[rng.nextInt(rawKeys.len)]
      if src in prevKv and src != dst:
        var candKv = prevKv
        candKv[dst] = prevKv[src]
        let r = v.clone(src, dst)
        logOp("step=" & $step & " clone(" & src & "->" & dst & ") -> " & (if r.isOk: "ok" else: $r.error.kind))
        if r.isOk:
          liveKv = candKv
          let curSeq = v.stats().writtenFrameSeq
          if syncOnWrite:
            recordAdmissible(curSeq, liveKv)
            minDurableSeq = max(minDurableSeq, curSeq)
        else:
          if not kvEqual(readFullKv(v), prevKv):
            failVopr("failed clone mutated live RAM!")
          if syncOnWrite and walRollbackIncomplete():
            recordAdmissible(prevSeq + 1'u64, candKv)

    elif opChoice < 44:
      # 4. Raw del or delRange
      if rng.chance(2, 3):
        let k = rawKeys[rng.nextInt(rawKeys.len)]
        var candKv = prevKv
        candKv.del(k)
        let r = v.del(k)
        logOp("step=" & $step & " del(" & k & ") -> " & (if r.isOk: "ok" else: $r.error.kind))
        if r.isOk:
          liveKv = candKv
          let curSeq = v.stats().writtenFrameSeq
          if syncOnWrite and r.value:
            recordAdmissible(curSeq, liveKv)
            minDurableSeq = max(minDurableSeq, curSeq)
        else:
          if not kvEqual(readFullKv(v), prevKv):
            failVopr("failed del mutated live RAM!")
          if syncOnWrite and walRollbackIncomplete():
            recordAdmissible(prevSeq + 1'u64, candKv)
      else:
        let a = rawKeys[rng.nextInt(4)]
        let b = rawKeys[4 + rng.nextInt(4)]
        var candKv = prevKv
        for k in rawKeys:
          if k >= a and k < b:
            candKv.del(k)
        let r = v.delRange(a, b)
        logOp("step=" & $step & " delRange(" & a & "," & b & ") -> " & (if r.isOk: "ok" else: $r.error.kind))
        if r.isOk:
          liveKv = candKv
          let curSeq = v.stats().writtenFrameSeq
          if syncOnWrite and r.value > 0:
            recordAdmissible(curSeq, liveKv)
            minDurableSeq = max(minDurableSeq, curSeq)
        else:
          if not kvEqual(readFullKv(v), prevKv):
            failVopr("failed delRange mutated live RAM!")
          if syncOnWrite and walRollbackIncomplete():
            recordAdmissible(prevSeq + 1'u64, candKv)

    elif opChoice < 54:
      # 5. Atomic OCC bank transfer via VolumeTx
      let delta = int64(1 + rng.nextInt(200))
      let dirFlag = rng.chance(1, 2)
      let wantFlush = rng.chance(2, 3)
      let wantSync = rng.chance(2, 3)
      let r = v.transact(
        proc(tx: VolumeTx): Result[void, CowError] {.gcsafe, raises: [].} =
          let aRes = readVal[int64](tx, "bank:a")
          if aRes.isErr: return err(aRes.error)
          let bRes = readVal[int64](tx, "bank:b")
          if bRes.isErr: return err(bRes.error)
          if dirFlag:
            tx.putVal("bank:a", aRes.value - delta)
            tx.putVal("bank:b", bRes.value + delta)
          else:
            tx.putVal("bank:a", aRes.value + delta)
            tx.putVal("bank:b", bRes.value - delta)
          ok(),
        flushNow = wantFlush,
        sync = wantSync,
      )
      logOp("step=" & $step & " transact(flush=" & $wantFlush & ",sync=" & $wantSync & ") -> " & (if r.isOk: "ok" else: $r.error.kind))
      if r.isOk:
        liveKv = readFullKv(v)
        let curSeq = v.stats().writtenFrameSeq
        if wantFlush or syncOnWrite:
          recordAdmissible(curSeq, liveKv)
          if wantSync or syncOnWrite:
            minDurableSeq = max(minDurableSeq, curSeq)
      else:
        if not kvEqual(readFullKv(v), prevKv):
          failVopr("failed transact mutated live RAM!")
        if (wantFlush or syncOnWrite) and walRollbackIncomplete():
          # Compute candidate post-tx KV for the ambiguous fsync+truncate-fail window
          var candKv = prevKv
          var aVal, bVal: int64
          copyMem(addr aVal, unsafeAddr prevKv["bank:a"][0], 8)
          copyMem(addr bVal, unsafeAddr prevKv["bank:b"][0], 8)
          if dirFlag:
            aVal -= delta; bVal += delta
          else:
            aVal += delta; bVal -= delta
          var aBuf, bBuf = newSeq[byte](8)
          copyMem(addr aBuf[0], addr aVal, 8)
          copyMem(addr bBuf[0], addr bVal, 8)
          candKv["bank:a"] = aBuf
          candKv["bank:b"] = bBuf
          recordAdmissible(prevSeq + 1'u64, candKv)

    elif opChoice < 70:
      # 6. Collection[T] put / del / putBatch / delBatch (secondary index atomicity!)
      let sub = rng.nextInt(4)
      let wantFlush = rng.chance(2, 3)
      let wantSync = rng.chance(2, 3)
      var okOp = false
      var errKindStr = ""
      case sub
      of 0:
        let pk = pks[rng.nextInt(pks.len)]
        var tags: seq[string]
        for _ in 0 ..< rng.nextInt(3):
          tags.add(tagPool[rng.nextInt(tagPool.len)])
        let it = VoprItem(group: groups[rng.nextInt(groups.len)], tags: tags, score: int64(step), note: "n" & $step)
        let r = col.put(pk, it, flushNow = wantFlush, sync = wantSync)
        okOp = r.isOk
        if r.isErr: errKindStr = $r.error.kind
        logOp("step=" & $step & " col.put(" & pk & ",fl=" & $wantFlush & ",sy=" & $wantSync & ") -> " & (if okOp: "ok" else: errKindStr))
      of 1:
        let pk = pks[rng.nextInt(pks.len)]
        let r = col.del(pk, flushNow = wantFlush, sync = wantSync)
        okOp = r.isOk
        if r.isErr: errKindStr = $r.error.kind
        logOp("step=" & $step & " col.del(" & pk & ",fl=" & $wantFlush & ",sy=" & $wantSync & ") -> " & (if okOp: "ok" else: errKindStr))
      of 2:
        var batch: seq[(string, VoprItem)]
        for _ in 0 ..< 1 + rng.nextInt(3):
          let pk = pks[rng.nextInt(pks.len)]
          var tags: seq[string]
          for _ in 0 ..< rng.nextInt(2):
            tags.add(tagPool[rng.nextInt(tagPool.len)])
          batch.add((pk, VoprItem(group: groups[rng.nextInt(groups.len)], tags: tags, score: int64(step), note: "b" & $step)))
        let r = col.putBatch(batch, flushNow = wantFlush, sync = wantSync)
        okOp = r.isOk
        if r.isErr: errKindStr = $r.error.kind
        logOp("step=" & $step & " col.putBatch(" & $batch.len & ",fl=" & $wantFlush & ",sy=" & $wantSync & ") -> " & (if okOp: "ok" else: errKindStr))
      else:
        var delPks: seq[string]
        for _ in 0 ..< 1 + rng.nextInt(3):
          delPks.add(pks[rng.nextInt(pks.len)])
        let r = col.delBatch(delPks, flushNow = wantFlush, sync = wantSync)
        okOp = r.isOk
        if r.isErr: errKindStr = $r.error.kind
        logOp("step=" & $step & " col.delBatch(" & $delPks.len & ",fl=" & $wantFlush & ",sy=" & $wantSync & ") -> " & (if okOp: "ok" else: errKindStr))

      if okOp:
        liveKv = readFullKv(v)
        let curSeq = v.stats().writtenFrameSeq
        if wantFlush or syncOnWrite:
          recordAdmissible(curSeq, liveKv)
          if wantSync or syncOnWrite:
            minDurableSeq = max(minDurableSeq, curSeq)
      else:
        if not kvEqual(readFullKv(v), prevKv):
          failVopr("failed Collection op mutated live RAM or indexes!")
        # If WAL-before-RAM wrote full frame then failed BOTH fsync & rollback truncate,
        # disk might hold the committed batch on power-cut even though RAM rolled back.
        # Record a sentinel by re-applying on a scratch clone if needed — or disable
        # double-fault ambiguity only when verifying exact KV; bank+verifyCollection ALWAYS hold!
        if (wantFlush or syncOnWrite) and walRollbackIncomplete():
          # Double fault (WAL write + failed/un-fsynced rollback): disk may recover
          # this atomic batch on power cut while bank + verifyCollection MUST hold!
          ambiguousSeqs.incl(prevSeq + 1'u64)

    elif opChoice < 80:
      # 7. Explicit flush(sync = true/false)
      let wantSync = rng.chance(2, 3)
      let hadPending = v.stats().pendingOps > 0
      let r = v.flush(sync = wantSync)
      logOp("step=" & $step & " flush(sync=" & $wantSync & ") -> " & (if r.isOk: "ok(" & $r.value & ")" else: $r.error.kind) & " fault=" & gFault.lastFaultOp)
      if r.isOk:
        recordAdmissible(r.value, liveKv)
        if wantSync:
          minDurableSeq = max(minDurableSeq, r.value)
      else:
        if hadPending:
          # Flush of already-in-RAM pendingOps might have written full WAL frame before failing fsync/dirSync
          recordAdmissible(prevSeq + 1'u64, liveKv)
        # fsyncgate check: if WAL just became poisoned, blind flush(sync=true) with faults OFF MUST still fail!
        if v.stats().walPoisoned:
          gFault.active = false
          let blind = v.flush(sync = true)
          gFault.active = true
          if blind.isOk:
            failVopr("fsyncgate violated: blind flush(sync=true) succeeded on poisoned WAL!")

    elif opChoice < 87:
      # 8. Explicit save() streaming compaction (also heals WAL poison!)
      let hadPending = v.stats().pendingOps > 0
      let r = v.save()
      logOp("step=" & $step & " save() -> " & (if r.isOk: "ok(" & $r.value & ")" else: $r.error.kind) & " fault=" & gFault.lastFaultOp)
      if r.isOk:
        recordAdmissible(r.value, liveKv)
        minDurableSeq = max(minDurableSeq, r.value)
      else:
        # save() may have renamed snapshot.cow at prevSeq (+1 if pending) before failing fsyncDir/truncateWal
        let candSeq = if hadPending: prevSeq + 1'u64 else: prevSeq
        recordAdmissible(candSeq, liveKv)

    elif opChoice < 91:
      # 9. Pin / release MVCC snapshot (exercises CoW refcounts + link()!)
      if pinnedSnaps.len < 3 and rng.chance(2, 3):
        let sr = v.snapshot()
        if sr.isOk:
          pinnedSnaps.add(sr.value)
      elif pinnedSnaps.len > 0:
        let idx = rng.nextInt(pinnedSnaps.len)
        discard v.releaseSnapshot(pinnedSnaps[idx])
        pinnedSnaps.delete(idx)

    elif opChoice < 94:
      # 10. Replication export -> follower apply (faults briefly paused for pure read export)
      gFault.active = false
      if not v.stats().walPoisoned and v.stats().durableFrameSeq > followerSeq:
        let ef = v.exportFrames(sinceSeq = followerSeq)
        if ef.isOk and ef.value.len > 0:
          let af = follower.applyFrames(ef.value)
          if af.isOk:
            followerSeq = follower.stats().durableFrameSeq
        elif ef.isErr and ef.error.kind == cowSeqGap:
          let es = v.exportSnapshot()
          if es.isOk and es.value.len > 0:
            let aSnap = follower.applySnapshot(es.value, allowRollback = true)
            if aSnap.isOk:
              followerSeq = follower.stats().durableFrameSeq
              let ef2 = v.exportFrames(sinceSeq = followerSeq)
              if ef2.isOk and ef2.value.len > 0:
                discard follower.applyFrames(ef2.value)
                followerSeq = follower.stats().durableFrameSeq
      gFault.active = true

    else:
      # 11. SIMULATED POWER CUT! Synthesize crashed disk image, reopen & verify!
      let cutMode = rng.nextInt(5)
      let crashImg = gDisk.synthesizePowerCut(rng, cutMode)
      inc gen
      let reopenDir = rootDir / ("vol_s" & $seed & "_g" & $gen)
      materializeImage(reopenDir, crashImg)

      gFault.active = false
      let reopenRes = openVolume(
        dir = reopenDir,
        createDir = false,
        syncOnWrite = syncOnWrite,
        maxBytes = maxBytes,
        autoCompactWalBytes = autoCompact,
        autoCompactWalRatio = 0,
      )
      logOp("step=" & $step & " POWER_CUT(mode=" & $cutMode & ",minSeq=" & $minDurableSeq & ") -> " & (if reopenRes.isOk: "ok(seq=" & $reopenRes.value.stats().durableFrameSeq & ")" else: $reopenRes.error))
      if reopenRes.isErr:
        failVopr("openVolume failed after power cut mode=" & $cutMode & ": " & $reopenRes.error)

      let rv = reopenRes.value
      let rColRes = openCollection[VoprItem](rv, "items", indexes = voprIndexes())
      if rColRes.isErr:
        rv.close()
        failVopr("openCollection failed after power cut: " & $rColRes.error)
      let rCol = rColRes.value

      let recSeq = rv.stats().durableFrameSeq
      if recSeq < minDurableSeq:
        rv.close()
        failVopr("DURABILITY LOSS after power cut mode=" & $cutMode & ": recovered seq=" & $recSeq & " < minDurableSeq=" & $minDurableSeq)

      checkBankAndCollection(rv, rCol, "post-crash seed=" & $seed & " step=" & $step & " mode=" & $cutMode)

      let recKv = readFullKv(rv)
      if recSeq notin ambiguousSeqs:
        if recSeq notin admissible:
          rv.close()
          failVopr("recovered unexpected seq=" & $recSeq & " (not in admissible table!)")
        let allowedList = admissible[recSeq]
        var matched = false
        for allowed in allowedList:
          if kvEqual(recKv, allowed):
            matched = true
            break
        if not matched:
          rv.close()
          failVopr("KV MISMATCH after power cut mode=" & $cutMode & " at seq=" & $recSeq & " (recKeys=" & $recKv.len & ")")

      # Chain recovery 45% of the time: keep running on top of the crashed+recovered disk!
      if rng.chance(45, 100):
        clearVoprHooks()
        for s in pinnedSnaps:
          discard v.releaseSnapshot(s)
        pinnedSnaps.setLen(0)
        v.close()
        if dirExists(activeDir): removeDir(activeDir)
        activeDir = reopenDir
        v = rv
        col = rCol
        liveKv = recKv
        minDurableSeq = recSeq
        admissible.clear()
        ambiguousSeqs.clear()
        recordAdmissible(recSeq, liveKv)
        # Re-sync follower baseline
        follower.close()
        follower = openVolume().get()
        followerSeq = 0'u64
        installVoprHooks(activeDir, seed xor uint64(step + 1) * 0x9E37'u64, failPct, partialPct)
      else:
        rv.close()
        removeDir(reopenDir)
        gFault.active = true

    # Continuous live invariants after every single op!
    gFault.active = false
    checkBankAndCollection(v, col, "live seed=" & $seed & " step=" & $step)
    if useQuota:
      doAssert v.stats().liveBytes <= maxBytes, "maxBytes quota exceeded!"
    gFault.active = true

# --- Oracle #2: SegmentStore + ZoneMap + Incarnation Reuse + fsyncgate VOPR --

type
  RecOracle = object
    loc: SegmentLoc
    data: seq[byte]

  SegOracle = object
    incarnation: uint64
    syncedRecs: seq[RecOracle]
    possibleRecs: seq[RecOracle]
    ambiguousTail: bool
    sealedSynced: bool
    sealedPossible: bool
    sealedIdx: seq[byte]
    droppedSynced: bool
    droppedPossible: bool
    hadPriorInc: bool          ## True if segment was dropped without dir-sync and recreated

proc runSegmentVoprSeed(seed: uint64, numOps: int, rootDir: string) =
  var rng = initRng(seed xor 0x5E60_5E60_1234_5678'u64)
  let failPct = 4 + rng.nextInt(12)
  let partialPct = 3 + rng.nextInt(8)

  var gen = 0
  var activeDir = rootDir / ("seg_s" & $seed & "_g" & $gen)
  if dirExists(activeDir): removeDir(activeDir)
  createDir(activeDir)

  var history: seq[string]
  template logOp(msg: string) =
    if history.len >= 120:
      history.delete(0)
    history.add(msg)

  template failVopr(msg: string) =
    stderr.writeLine("!!! SEGMENT VOPR FAILURE seed=" & $seed & " gen=" & $gen & " !!!")
    stderr.writeLine("Reason: " & msg)
    stderr.writeLine("Recent ops:")
    for h in history: stderr.writeLine("  " & h)
    stderr.writeLine("Recent fs trace:")
    for t in gDisk.traceLog: stderr.writeLine("  " & t)
    doAssert false, msg

  var s = openSegmentStore(dir = activeDir, createDir = true).get()
  var segs = initTable[uint64, SegOracle]()
  var syncedMeta = initTable[string, seq[byte]]()
  var possibleMeta = initTable[string, seq[seq[byte]]]()
  var zmSynced = false
  var zmExpectedIds: seq[uint64]

  installVoprHooks(activeDir, seed xor 0xABCDEF01'u64, failPct, partialPct)

  defer:
    clearVoprHooks()
    s.close()

  for step in 0 ..< numOps:
    gFault.lastFaultOp = ""
    gFault.lastSyncFailed = false
    gFault.lastTruncFailed = false
    gFault.segDatWrittenThisStep = false
    gFault.rollbackSyncFailed = false
    let segId = uint64(1 + rng.nextInt(5))
    let opChoice = rng.nextInt(100)

    if opChoice < 36:
      # 1. append(segId, payload, sync = true/false)
      let payload = makePayload(rng, 300)
      let wantSync = rng.chance(1, 2)
      let r = s.append(segId, payload, sync = wantSync)
      logOp("step=" & $step & " append(" & $segId & ",len=" & $payload.len & ",sync=" & $wantSync & ") -> " & (if r.isOk: "ok(off=" & $r.value.offset & ",inc=" & $r.value.incarnation & ")" else: $r.error.kind) & " fault=" & gFault.lastFaultOp)
      if r.isOk:
        let loc = r.value
        let prevWasUndirDropped = (segId in segs and segs[segId].droppedPossible and not segs[segId].droppedSynced)
        if segId notin segs or segs[segId].incarnation != loc.incarnation:
          segs[segId] = SegOracle(incarnation: loc.incarnation, hadPriorInc: prevWasUndirDropped)
        segs[segId].droppedSynced = false
        segs[segId].droppedPossible = false
        let ro = RecOracle(loc: loc, data: payload)
        segs[segId].possibleRecs.add(ro)
        if wantSync:
          # Syncing segment makes all prior un-synced records on it durable too!
          segs[segId].syncedRecs = segs[segId].possibleRecs
      else:
        if gFault.segDatWrittenThisStep and segId in segs:
          # Failed re-creation of a dropped segment that already wrote bytes and
          # then failed/did-not-sync rollback truncate can leave an empty 20-byte
          # header on disk (0 records) on power cut.
          if segs[segId].droppedSynced and (gFault.lastTruncFailed or gFault.lastSyncFailed or gFault.rollbackSyncFailed):
            segs[segId].droppedSynced = false
            segs[segId].droppedPossible = true
          if wantSync and (gFault.lastSyncFailed or gFault.lastTruncFailed or gFault.rollbackSyncFailed):
            segs[segId].ambiguousTail = true

    elif opChoice < 50:
      # 2. syncSegment(segId)
      let r = s.syncSegment(segId)
      logOp("step=" & $step & " syncSegment(" & $segId & ") -> " & (if r.isOk: "ok" else: $r.error.kind) & " fault=" & gFault.lastFaultOp)
      if r.isOk and segId in segs and not segs[segId].droppedPossible:
        segs[segId].syncedRecs = segs[segId].possibleRecs

    elif opChoice < 60:
      # 3. sealIndex(segId, idxBytes, sync = true/false)
      if segId in segs and not segs[segId].droppedPossible and not segs[segId].sealedPossible:
        let idxData = makePayload(rng, 128)
        let wantSync = rng.chance(2, 3)
        let r = s.sealIndex(segId, idxData, sync = wantSync)
        logOp("step=" & $step & " sealIndex(" & $segId & ",sync=" & $wantSync & ") -> " & (if r.isOk: "ok" else: $r.error.kind) & " fault=" & gFault.lastFaultOp)
        if r.isOk:
          segs[segId].sealedIdx = idxData
          segs[segId].sealedPossible = true
          if wantSync:
            segs[segId].sealedSynced = true
            segs[segId].syncedRecs = segs[segId].possibleRecs
        else:
          # Rename may have landed before fsyncDir failed
          if idxData.len >= 0:
            segs[segId].sealedIdx = idxData
            segs[segId].sealedPossible = true

    elif opChoice < 70:
      # 4. dropSegment(segId, syncDir = true/false)
      let wantSyncDir = rng.chance(2, 3)
      let r = s.dropSegment(segId, syncDir = wantSyncDir)
      logOp("step=" & $step & " dropSegment(" & $segId & ",syncDir=" & $wantSyncDir & ") -> " & (if r.isOk: "ok" else: $r.error.kind) & " fault=" & gFault.lastFaultOp)
      if r.isOk:
        if segId in segs:
          segs[segId].droppedPossible = true
          if wantSyncDir:
            segs[segId].droppedSynced = true
            segs[segId].syncedRecs.setLen(0)
            segs[segId].possibleRecs.setLen(0)
            segs[segId].sealedSynced = false
      else:
        # Partial drop (.drop marker written before unlink/fsyncDir failed) makes drop possible on reopen!
        if segId in segs:
          segs[segId].droppedPossible = true

    elif opChoice < 80:
      # 5. iterRecords(segId) — triggers poisoned-segment osPwriteAll re-dirty + torn-tail repair!
      var seenCount = 0
      let r = s.iterRecords(
        segId,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
          inc seenCount
          true,
      )
      logOp("step=" & $step & " iterRecords(" & $segId & ") -> " & (if r.isOk: "ok(n=" & $r.value.count & ")" else: $r.error.kind) & " fault=" & gFault.lastFaultOp)

    elif opChoice < 87:
      # 6. writeMeta / saveZoneMaps
      if rng.chance(1, 2):
        let mName = "meta_" & $(rng.nextInt(3))
        let mData = makePayload(rng, 128)
        let wantSync = rng.chance(2, 3)
        let r = s.writeMeta(mName, mData, sync = wantSync)
        logOp("step=" & $step & " writeMeta(" & mName & ",sync=" & $wantSync & ") -> " & (if r.isOk: "ok" else: $r.error.kind))
        if mName notin possibleMeta:
          possibleMeta[mName] = @[]
        possibleMeta[mName].add(mData)
        if r.isOk and wantSync:
          syncedMeta[mName] = mData
      else:
        # Build accurate ZoneMaps for all currently live segments and save!
        gFault.active = false
        var maps: seq[SegmentZoneMap]
        var curIds = s.listSegments()
        curIds.sort()
        for id in curIds:
          var zm = initZoneMap(id, @[("k", 8, 0.05)])
          zm.observeRecord()
          zm.observeInt(int64(id * 10'u64))
          zm.observeField("k", "v" & $id)
          maps.add(zm)
        gFault.active = true
        let r = s.saveZoneMaps(maps, name = "vopr_zm", sync = true)
        logOp("step=" & $step & " saveZoneMaps(n=" & $maps.len & ") -> " & (if r.isOk: "ok" else: $r.error.kind))
        if r.isOk:
          zmSynced = true
          zmExpectedIds = curIds

    elif opChoice < 93:
      # 7. Live read verification of all synced records!
      gFault.active = false
      for id, so in segs.pairs:
        if not so.droppedPossible:
          for rec in so.syncedRecs:
            let rr = s.read(rec.loc)
            if rr.isErr or rr.value != rec.data:
              failVopr("live read mismatch on seg " & $id & " off=" & $rec.loc.offset & ": " & (if rr.isErr: $rr.error else: "data mismatch"))
      gFault.active = true

    else:
      # 8. SIMULATED POWER CUT!
      let cutMode = rng.nextInt(5)
      let crashImg = gDisk.synthesizePowerCut(rng, cutMode)
      inc gen
      let reopenDir = rootDir / ("seg_s" & $seed & "_g" & $gen)
      materializeImage(reopenDir, crashImg)

      gFault.active = false
      let reopenRes = openSegmentStore(dir = reopenDir, createDir = false)
      logOp("step=" & $step & " POWER_CUT(mode=" & $cutMode & ") -> " & (if reopenRes.isOk: "ok" else: $reopenRes.error))
      if reopenRes.isErr:
        failVopr("openSegmentStore failed after power cut mode=" & $cutMode & ": " & $reopenRes.error)

      let rs = reopenRes.value
      let present = rs.listSegments()

      # Check every surviving segment scans cleanly with ZERO corruption
      for id in present:
        var scanned: seq[RecOracle]
        let ir = rs.iterRecords(
          id,
          proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
            scanned.add(RecOracle(loc: loc, data: @data))
            true,
        )
        if ir.isErr:
          rs.close()
          failVopr("iterRecords failed on reopened seg " & $id & " (mode=" & $cutMode & "): " & $ir.error)
        for rec in scanned:
          let rr = rs.read(rec.loc)
          if rr.isErr or rr.value != rec.data:
            rs.close()
            failVopr("reopened read mismatch on seg " & $id & " off=" & $rec.loc.offset)

      # Verify durability & drop guarantees against oracle
      for id, so in segs.pairs:
        if so.droppedSynced and (id in present):
          rs.close()
          failVopr("DROP LOST after power cut mode=" & $cutMode & ": synced-dropped seg " & $id & " resurrected!")
        if not so.droppedPossible and so.syncedRecs.len > 0:
          if id notin present:
            rs.close()
            failVopr("SEGMENT LOST after power cut mode=" & $cutMode & ": synced seg " & $id & " vanished!")
          for rec in so.syncedRecs:
            var rr = rs.read(rec.loc)
            if rr.isErr and rr.error.kind == cowStaleHandle:
              # A torn-tail repair gives the segment a new incarnation, so old
              # locators fail cleanly. The synced bytes must stay at the same offset.
              var cur = rec.loc
              cur.incarnation = 0'u64
              rr = rs.read(cur)
            if rr.isErr or rr.value != rec.data:
              rs.close()
              failVopr("SYNCED RECORD LOST after power cut mode=" & $cutMode & " seg=" & $id & " off=" & $rec.loc.offset & ": " & (if rr.isErr: $rr.error else: "bytes differ"))
        if so.sealedSynced and not so.droppedPossible:
          let rx = rs.readIndex(id)
          if rx.isErr or rx.value != so.sealedIdx:
            rs.close()
            failVopr("SEALED INDEX LOST after power cut mode=" & $cutMode & " seg=" & $id)

      # Check ZoneMap load never corrupts
      let zmRes = rs.loadZoneMaps(name = "vopr_zm")
      if zmSynced:
        if zmRes.isErr:
          rs.close()
          failVopr("synced ZoneMap failed to load after power cut mode=" & $cutMode & ": " & $zmRes.error)
      else:
        if zmRes.isErr and zmRes.error.kind != cowNotFound:
          rs.close()
          failVopr("unsynced ZoneMap corrupted on power cut mode=" & $cutMode & ": " & $zmRes.error)

      # Chain recovery 45% of the time: keep running on top of crashed+recovered SegmentStore!
      if rng.chance(45, 100):
        clearVoprHooks()
        s.close()
        if dirExists(activeDir): removeDir(activeDir)
        activeDir = reopenDir
        s = rs
        # Re-sync oracle from exact recovered state
        segs.clear()
        for id in s.listSegments():
          var so = SegOracle()
          var recs: seq[RecOracle]
          let ir = s.iterRecords(
            id,
            proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
              recs.add(RecOracle(loc: loc, data: @data))
              true,
          )
          doAssert ir.isOk
          if recs.len > 0:
            so.incarnation = recs[0].loc.incarnation
          so.syncedRecs = recs
          so.possibleRecs = recs
          let rx = s.readIndex(id)
          if rx.isOk:
            so.sealedSynced = true
            so.sealedPossible = true
            so.sealedIdx = rx.value
          segs[id] = so
        zmSynced = s.loadZoneMaps(name = "vopr_zm").isOk
        installVoprHooks(activeDir, seed xor uint64(step + 1) * 0x517C'u64, failPct, partialPct)
      else:
        rs.close()
        removeDir(reopenDir)
        gFault.active = true

suite "nim-cow deterministic seeded VOPR power-loss & fault-injection oracle":
  let singleSeedStr = getEnv("COW_VOPR_SEED", "")
  let numSeeds =
    if singleSeedStr.len > 0: 1
    else: max(1, parseInt(getEnv("COW_VOPR_SEEDS", "3")))
  let numOps = max(50, parseInt(getEnv("COW_VOPR_OPS", "220")))
  let baseSeed =
    if singleSeedStr.len > 0: parseBiggestUInt(singleSeedStr)
    else: 0x2026_1218_0000_0001'u64

  test "Volume + Collection[T] + VolumeTx + CoW + Quota + Replication survives seeded power cuts & syscall faults":
    let rootDir = voprBaseTempDir() / ("nim_cow_vopr_vol_" & $getCurrentProcessId())
    if dirExists(rootDir): removeDir(rootDir)
    createDir(rootDir)
    defer:
      clearVoprHooks()
      if dirExists(rootDir): removeDir(rootDir)
    for i in 0 ..< numSeeds:
      runVolumeVoprSeed(baseSeed + uint64(i), numOps, rootDir)

  test "SegmentStore + ZoneMap + Incarnation Reuse + fsyncgate survives seeded power cuts & syscall faults":
    let rootDir = voprBaseTempDir() / ("nim_cow_vopr_seg_" & $getCurrentProcessId())
    if dirExists(rootDir): removeDir(rootDir)
    createDir(rootDir)
    defer:
      clearVoprHooks()
      if dirExists(rootDir): removeDir(rootDir)
    for i in 0 ..< numSeeds:
      runSegmentVoprSeed(baseSeed + uint64(i), numOps, rootDir)
