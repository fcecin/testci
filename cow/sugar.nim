## Ergonomic sugar layer for `nim-cow` (scoped RAII blocks, map operators, and
## MVCC iterators).
##
## Every operation in `cow/sugar` wraps the non-raising `Result[T, CowError]`
## core in a typed `CowException` (`err*: CowError`), keeping the core 100%
## deterministic and `{.raises: [].}` while giving scripts, prototypes, and
## application code an idiomatic Nim surface:
##
## .. code-block:: nim
##   import cow
##
##   withVolume(vol, "barn"):
##     vol["eggs"] = "6"
##     vol.sync()
##
##   withVolume(vol, "barn"):
##     echo vol["eggs"]

import std/macros
import results
import ./[types, volume, index, segments]

type
  CowException* = object of CatchableError
    ## Exception raised by `cow/sugar` helpers when an underlying `Result` fails.
    ## Inspect `err.kind` (`CowErrorKind`) to handle specific error classes.
    err*: CowError

proc newCowException*(e: CowError): ref CowException {.noinline, gcsafe, raises: [].} =
  ## Constructs a `CowException` carrying `e`.
  result = newException(CowException, $e)
  result.err = e

proc raiseCow*(e: CowError) {.noinline, gcsafe, raises: [CowException].} =
  ## Raises `CowException` carrying `e`.
  raise newCowException(e)

proc unwrapOrRaise*[T](r: Result[T, CowError]): T {.inline, gcsafe, raises: [CowException].} =
  ## Unwraps `r` or raises `CowException`.
  if r.isErr:
    raiseCow(r.error)
  r.value

proc unwrapOrRaise*(r: Result[void, CowError]) {.inline, gcsafe, raises: [CowException].} =
  ## Checks `r` or raises `CowException`.
  if r.isErr:
    raiseCow(r.error)

# --- Scoped RAII macros (work at top level and inside procs) -----------------

proc buildScopedStore(
    volIdent: NimNode,
    openSym: NimNode,
    closeSym: NimNode,
    closeCheckedSym: NimNode,
    unwrapSym: NimNode,
    args: NimNode,
    extraArgs: openArray[NimNode] = [],
): NimNode =
  if args.len < 1:
    error("expected a body block", volIdent)
  let body = args[^1]
  var openCall = newCall(openSym)
  for ea in extraArgs:
    openCall.add(ea)
  for i in 0 ..< args.len - 1:
    openCall.add(args[i])
  let curExcSym = bindSym("getCurrentException")
  let prevExcSym = genSym(nskLet, "cowPrevExc")
  let normalExitSym = genSym(nskVar, "cowNormalExit")
  quote do:
    if true:
      let `volIdent` = `unwrapSym`(`openCall`)
      let `prevExcSym` = `curExcSym`()
      var `normalExitSym` = false
      try:
        if true:
          `body`
        `normalExitSym` = true
      finally:
        if `normalExitSym` or (`prevExcSym`.isNil and `curExcSym`().isNil):
          `unwrapSym`(`closeCheckedSym`(`volIdent`))
        else:
          `closeSym`(`volIdent`)

macro withVolume*(vol: untyped, args: varargs[untyped]): untyped =
  ## Opens a `Volume` bound to `vol`, runs the trailing block, and guarantees
  ## cleanup on every exit path (normal exit, early `return`/`break`, or
  ## exception). Any arguments before the block are forwarded to `openVolume`.
  ##
  ## .. code-block:: nim
  ##   withVolume(vol):
  ##     vol["eggs"] = "6"
  ##
  ##   withVolume(vol, "barn", hooks = coalescedFlush()):
  ##     vol["eggs"] = "6"
  buildScopedStore(
    vol,
    bindSym("openVolume"),
    bindSym("close"),
    bindSym("closeChecked"),
    bindSym("unwrapOrRaise"),
    args,
  )

macro withEphemeralVolume*(vol: untyped, args: varargs[untyped]): untyped =
  ## Opens a pure RAM-only, zero-WAL `Volume` (`dir = ""`, `trackWal = false`)
  ## bound to `vol`, runs the trailing block, and frees its C memory on exit.
  ## Use this for off-GC Copy-on-Write shared memory across OS threads when you
  ## never flush to disk and want zero pending-WAL buffer growth.
  ## Optional keyword arguments (such as `maxBytes` or `verifyOnRead`) are
  ## forwarded to `openVolume`.
  ##
  ## .. code-block:: nim
  ##   withEphemeralVolume(vol):
  ##     vol["tick"] = "1"
  buildScopedStore(
    vol,
    bindSym("openVolume"),
    bindSym("close"),
    bindSym("closeChecked"),
    bindSym("unwrapOrRaise"),
    args,
    extraArgs = [
      newTree(nnkExprEqExpr, ident("dir"), newLit("")),
      newTree(nnkExprEqExpr, ident("trackWal"), newLit(false)),
    ],
  )

macro withSegmentStore*(segs: untyped, args: varargs[untyped]): untyped =
  ## Opens a `SegmentStore` bound to `segs`, runs the trailing block, and
  ## guarantees cleanup on every exit path (`closeChecked()` on normal exit,
  ## `close()` on exception without masking the body's error). Any arguments
  ## before the block are forwarded to `openSegmentStore`.
  buildScopedStore(
    segs,
    bindSym("openSegmentStore"),
    bindSym("close"),
    bindSym("closeChecked"),
    bindSym("unwrapOrRaise"),
    args,
  )

macro withSnapshot*(vol: typed, snap: untyped, body: untyped): untyped =
  ## Takes an O(1) Copy-on-Write snapshot bound to `snap`, runs `body`, and
  ## guarantees `releaseSnapshot(snap)` in `finally`.
  let vRef = genSym(nskLet, "vRef")
  let snapSym = bindSym("snapshot")
  let relSym = bindSym("releaseSnapshot")
  let unwrapSym = bindSym("unwrapOrRaise")
  quote do:
    if true:
      let `vRef` = `vol`
      let `snap` = `unwrapSym`(`snapSym`(`vRef`))
      try:
        `body`
      finally:
        discard `relSym`(`vRef`, `snap`)

macro withCursor*(vol: typed, cur: untyped, args: varargs[untyped]): untyped =
  ## Opens an MVCC `VolumeCursor` bound to `cur`, runs the trailing block, and
  ## guarantees `cur.close()` in `finally`. Optional arguments before the block
  ## (e.g., `reverse = true`) are forwarded to `openCursor`.
  if args.len < 1:
    error("expected a body block", cur)
  let body = args[^1]
  let vRef = genSym(nskLet, "vRef")
  let openCurSym = bindSym("openCursor")
  let closeSym = bindSym("close")
  let unwrapSym = bindSym("unwrapOrRaise")
  var callNode = newCall(openCurSym, vRef)
  for i in 0 ..< args.len - 1:
    callNode.add(args[i])
  quote do:
    if true:
      let `vRef` = `vol`
      let `cur` = `unwrapSym`(`callNode`)
      try:
        `body`
      finally:
        `closeSym`(`cur`)

macro withPrefixCursor*(
    vol: typed, prefix: string, cur: untyped, args: varargs[untyped]
): untyped =
  ## Opens a prefix-bounded MVCC `VolumeCursor` bound to `cur` and guarantees
  ## `cur.close()` in `finally`. Optional arguments before the block (e.g.,
  ## `reverse = true`) are forwarded to `openPrefixCursor`.
  if args.len < 1:
    error("expected a body block", cur)
  let body = args[^1]
  let vRef = genSym(nskLet, "vRef")
  let openCurSym = bindSym("openPrefixCursor")
  let closeSym = bindSym("close")
  let unwrapSym = bindSym("unwrapOrRaise")
  var callNode = newCall(openCurSym, vRef, prefix)
  for i in 0 ..< args.len - 1:
    callNode.add(args[i])
  quote do:
    if true:
      let `vRef` = `vol`
      let `cur` = `unwrapSym`(`callNode`)
      try:
        `body`
      finally:
        `closeSym`(`cur`)

macro withCursorAt*(
    vol: typed, snap: typed, cur: untyped, args: varargs[untyped]
): untyped =
  ## Opens an MVCC `VolumeCursor` over existing snapshot `snap` bound to `cur`,
  ## runs the trailing block, and guarantees `cur.close()` in `finally`.
  ## Optional arguments before the block (e.g., `reverse = true`) are
  ## forwarded to `openCursorAt`.
  if args.len < 1:
    error("expected a body block", cur)
  let body = args[^1]
  let vRef = genSym(nskLet, "vRef")
  let openCurSym = bindSym("openCursorAt")
  let closeSym = bindSym("close")
  let unwrapSym = bindSym("unwrapOrRaise")
  var callNode = newCall(openCurSym, vRef, snap)
  for i in 0 ..< args.len - 1:
    callNode.add(args[i])
  quote do:
    if true:
      let `vRef` = `vol`
      let `cur` = `unwrapSym`(`callNode`)
      try:
        `body`
      finally:
        `closeSym`(`cur`)

macro withPrefixCursorAt*(
    vol: typed, snap: typed, prefix: string, cur: untyped, args: varargs[untyped]
): untyped =
  ## Opens a prefix-bounded MVCC `VolumeCursor` over existing snapshot `snap`
  ## bound to `cur`, and guarantees `cur.close()` in `finally`. Optional
  ## arguments before the block are forwarded to `openPrefixCursorAt`.
  if args.len < 1:
    error("expected a body block", cur)
  let body = args[^1]
  let vRef = genSym(nskLet, "vRef")
  let openCurSym = bindSym("openPrefixCursorAt")
  let closeSym = bindSym("close")
  let unwrapSym = bindSym("unwrapOrRaise")
  var callNode = newCall(openCurSym, vRef, snap, prefix)
  for i in 0 ..< args.len - 1:
    callNode.add(args[i])
  quote do:
    if true:
      let `vRef` = `vol`
      let `cur` = `unwrapSym`(`callNode`)
      try:
        `body`
      finally:
        `closeSym`(`cur`)

macro withBatch*(vol: typed, batch: untyped, args: varargs[untyped]): untyped =
  ## Creates a `WriteBatch` bound to `batch`, runs the trailing block, and
  ## commits the batch atomically when the block finishes normally. If the block
  ## raises or exits early (`return`/`break`), the batch is discarded untouched.
  ## Optional arguments before the block (e.g., `flushNow = true`, `sync = false`)
  ## are forwarded to `commit`.
  if args.len < 1:
    error("expected a body block", batch)
  let body = args[^1]
  let vRef = genSym(nskLet, "vRef")
  let wbSym = bindSym("WriteBatch")
  let commitSym = bindSym("commit")
  let unwrapSym = bindSym("unwrapOrRaise")
  var callNode = newCall(commitSym, vRef, batch)
  for i in 0 ..< args.len - 1:
    callNode.add(args[i])
  quote do:
    if true:
      let `vRef` = `vol`
      var `batch`: `wbSym`
      if true:
        `body`
      `unwrapSym`(`callNode`)

macro withTx*(vol: typed, tx: untyped, args: varargs[untyped]): untyped =
  ## Runs the trailing block inside an optimistic serializable MVCC `VolumeTx`
  ## bound to `tx`, automatically retrying up to `maxRetries` times (default 16)
  ## on `cowVersionMismatch` conflicts.
  ##
  ## Optional keyword arguments before the body block:
  ## * `maxRetries = 16`
  ## * `flushNow = false`
  ## * `sync = true`
  ##
  ## A post-commit hook error (for example `cowVersionMismatch` from `onWrite`)
  ## never runs the body again, because the writes are already applied.
  ##
  ## Exits cleanly without committing if the body raises an exception or exits
  ## early (`return` / `break` / `continue`). Because `withTx` expands to a
  ## retry loop, a bare `break` or `continue` aborts the transaction once; use
  ## a labeled `break outer` to break an enclosing loop.
  if args.len < 1:
    error("expected a body block", tx)
  let body = args[^1]
  let vRef = genSym(nskLet, "vRef")
  let maxRetSym = genSym(nskLet, "maxRet")
  let attemptSym = genSym(nskVar, "txAttempt")
  let keepGoingSym = genSym(nskVar, "txKeepGoing")
  let committedSym = genSym(nskVar, "txCommitted")
  let errVarSym = genSym(nskLet, "txErr")
  let excSym = genSym(nskLet, "txExc")
  let beginTxSym = bindSym("beginTx")
  let commitSym = bindSym("commit")
  let abortSym = bindSym("abort")
  let txCommittedSym = bindSym("committed")
  let unwrapSym = bindSym("unwrapOrRaise")
  let raiseCowSym = bindSym("raiseCow")
  let cowExcSym = bindSym("CowException")
  let verMisSym = bindSym("cowVersionMismatch")
  let invArgSym = bindSym("cowInvalidArg")
  let cowErrSym = bindSym("cowErr")

  var maxRetriesExpr = newLit(16)
  var commitCall = newCall(commitSym, tx)
  for i in 0 ..< args.len - 1:
    let a = args[i]
    if a.kind == nnkExprEqExpr and a[0].kind in {nnkIdent, nnkSym} and eqIdent(a[0], "maxRetries"):
      maxRetriesExpr = a[1]
    else:
      commitCall.add(a)

  quote do:
    if true:
      let `vRef` = `vol`
      let `maxRetSym` = `maxRetriesExpr`
      if `maxRetSym` < 0:
        `raiseCowSym`(`cowErrSym`(`invArgSym`, "negative maxRetries"))
      var `attemptSym` = 0
      var `keepGoingSym` = true
      while `keepGoingSym` and `attemptSym` <= `maxRetSym`:
        `keepGoingSym` = false
        let `tx` = `unwrapSym`(`beginTxSym`(`vRef`))
        var `committedSym` = false
        try:
          try:
            if true:
              `body`
            let `errVarSym` = `commitCall`
            if `errVarSym`.isOk:
              `committedSym` = true
            elif `errVarSym`.error.kind == `verMisSym` and not `txCommittedSym`(`tx`) and
                `attemptSym` < `maxRetSym`:
              `keepGoingSym` = true
              inc `attemptSym`
            else:
              `raiseCowSym`(`errVarSym`.error)
          except `cowExcSym` as `excSym`:
            # Retry only a conflict found before the commit applied the writes.
            if `excSym`.err.kind == `verMisSym` and not `txCommittedSym`(`tx`) and
                `attemptSym` < `maxRetSym`:
              `keepGoingSym` = true
              inc `attemptSym`
            else:
              raise
        finally:
          if not `committedSym`:
            `abortSym`(`tx`)

# --- Volume map-like operators & durability helpers --------------------------

proc `[]=`*(v: Volume, key: string, val: string) {.gcsafe, raises: [CowException].} =
  ## Stores string `val` under `key`, raising `CowException` on error.
  let r = v.put(key, val)
  if r.isErr:
    raiseCow(r.error)

proc `[]=`*(v: Volume, key: uint64, val: string) {.gcsafe, raises: [CowException].} =
  ## Stores string `val` under big-endian `uint64` `key`, raising `CowException` on error.
  let r = v.put(key, val)
  if r.isErr:
    raiseCow(r.error)

proc `[]=`*(v: Volume, key: int64, val: string) {.gcsafe, raises: [CowException].} =
  ## Stores string `val` under signed `int64` `key`, raising `CowException` on error.
  let r = v.put(key, val)
  if r.isErr:
    raiseCow(r.error)

proc `[]=`*(
    v: Volume, key: string, val: openArray[byte]
) {.gcsafe, raises: [CowException].} =
  ## Stores raw byte slice `val` under `key`, raising `CowException` on error.
  let r = v.put(key, val)
  if r.isErr:
    raiseCow(r.error)

proc `[]=`*(
    v: Volume, key: uint64, val: openArray[byte]
) {.gcsafe, raises: [CowException].} =
  ## Stores raw byte slice `val` under big-endian `uint64` `key`.
  let r = v.put(key, val)
  if r.isErr:
    raiseCow(r.error)

proc `[]=`*(
    v: Volume, key: int64, val: openArray[byte]
) {.gcsafe, raises: [CowException].} =
  ## Stores raw byte slice `val` under signed `int64` `key`.
  let r = v.put(key, val)
  if r.isErr:
    raiseCow(r.error)

proc `[]`*(v: Volume, key: string): string {.gcsafe, raises: [CowException].} =
  ## Atomically reads `key` as a string (verifying CRC32), raising `CowException`
  ## if missing or corrupted.
  let r = v.readString(key)
  if r.isErr:
    raiseCow(r.error)
  r.value

proc `[]`*(v: Volume, key: uint64): string {.gcsafe, raises: [CowException].} =
  ## Atomically reads big-endian `uint64` `key` as a string.
  let r = v.readString(key)
  if r.isErr:
    raiseCow(r.error)
  r.value

proc `[]`*(v: Volume, key: int64): string {.gcsafe, raises: [CowException].} =
  ## Atomically reads signed `int64` `key` as a string.
  let r = v.readString(key)
  if r.isErr:
    raiseCow(r.error)
  r.value

proc `[]`*(
    v: Volume, snap: SnapId, key: string
): string {.gcsafe, raises: [CowException].} =
  ## Reads `key` as a string from frozen MVCC snapshot `snap`.
  let h = v.lookupAt(snap, key)
  if h.isErr:
    raiseCow(h.error)
  let s = v.readString(h.value)
  if s.isErr:
    raiseCow(s.error)
  s.value

proc `[]`*(
    v: Volume, snap: SnapId, key: uint64
): string {.gcsafe, raises: [CowException].} =
  ## Reads big-endian `uint64` `key` as a string from frozen MVCC snapshot `snap`.
  v[snap, cowKey(key)]

proc `[]`*(
    v: Volume, snap: SnapId, key: int64
): string {.gcsafe, raises: [CowException].} =
  ## Reads signed `int64` `key` as a string from frozen MVCC snapshot `snap`.
  v[snap, cowKey(key)]

proc getOrDefault*(
    v: Volume, key: string, default = ""
): string {.gcsafe, raises: [CowException].} =
  ## Reads `key` as a string, returning `default` if `key` is absent (`cowNotFound`).
  ## Real errors (`cowBitRot`, `cowClosed`, etc.) still raise `CowException`.
  let r = v.readString(key)
  if r.isErr:
    if r.error.kind == cowNotFound:
      return default
    raiseCow(r.error)
  r.value

proc getOrDefault*(
    v: Volume, key: uint64, default = ""
): string {.gcsafe, raises: [CowException].} =
  ## Reads big-endian `uint64` `key` as a string, returning `default` if absent.
  v.getOrDefault(cowKey(key), default)

proc getOrDefault*(
    v: Volume, key: int64, default = ""
): string {.gcsafe, raises: [CowException].} =
  ## Reads signed `int64` `key` as a string, returning `default` if absent.
  v.getOrDefault(cowKey(key), default)

proc contains*(v: Volume, key: string): bool {.inline, gcsafe, raises: [].} =
  ## Returns `true` if `key` currently exists in `v` (`key in v`).
  v.exists(key)

proc contains*(v: Volume, key: uint64): bool {.inline, gcsafe, raises: [].} =
  ## Returns `true` if big-endian `uint64` `key` currently exists in `v`.
  v.exists(key)

proc contains*(v: Volume, key: int64): bool {.inline, gcsafe, raises: [].} =
  ## Returns `true` if signed `int64` `key` currently exists in `v`.
  v.exists(key)

proc len*(v: Volume): int {.inline, gcsafe, raises: [].} =
  ## Returns the number of live keys in `v`.
  int(v.stats().liveKeys)

proc delete*(v: Volume, key: string) {.gcsafe, raises: [CowException].} =
  ## Deletes `key` from `v` (no-op if absent), raising `CowException` on store error.
  let r = v.del(key)
  if r.isErr:
    raiseCow(r.error)

proc delete*(v: Volume, key: uint64) {.gcsafe, raises: [CowException].} =
  ## Deletes big-endian `uint64` `key` from `v` (no-op if absent).
  let r = v.del(key)
  if r.isErr:
    raiseCow(r.error)

proc delete*(v: Volume, key: int64) {.gcsafe, raises: [CowException].} =
  ## Deletes signed `int64` `key` from `v` (no-op if absent).
  let r = v.del(key)
  if r.isErr:
    raiseCow(r.error)

proc sync*(v: Volume) {.gcsafe, raises: [CowException].} =
  ## Flushes all pending changes into a checksummed WAL frame and fsyncs to disk.
  let r = v.flush(sync = true)
  if r.isErr:
    raiseCow(r.error)

proc compact*(v: Volume) {.gcsafe, raises: [CowException].} =
  ## Writes a deduplicated atomic `snapshot.cow` and truncates `wal.cow`.
  let r = v.save()
  if r.isErr:
    raiseCow(r.error)

# --- MVCC snapshot iterators (lock-free cursor traversal; pins values briefly) ---

iterator pairs*(v: Volume, reverse = false): tuple[key, val: string] {.raises: [CowException].} =
  ## Iterates over all `(key, value)` string pairs in sorted byte order
  ## (descending with `reverse = true`) over a pinned MVCC snapshot.
  ## Automatically closes the cursor even on `break`.
  let curRes = v.openCursor(reverse = reverse)
  if curRes.isErr:
    raiseCow(curRes.error)
  let cur = curRes.value
  try:
    while cur.valid():
      let sRes = v.readString(cur.handle())
      if sRes.isErr:
        raiseCow(sRes.error)
      yield (cur.key(), sRes.value)
      discard cur.next()
  finally:
    cur.close()

iterator prefix*(
    v: Volume, pfx: string, reverse = false
): tuple[key, val: string] {.raises: [CowException].} =
  ## Iterates over all `(key, value)` string pairs starting with `pfx` in sorted
  ## byte order (descending with `reverse = true`) over a pinned MVCC
  ## snapshot. Automatically closes the cursor even on `break`.
  let curRes = v.openPrefixCursor(pfx, reverse = reverse)
  if curRes.isErr:
    raiseCow(curRes.error)
  let cur = curRes.value
  try:
    while cur.valid():
      let sRes = v.readString(cur.handle())
      if sRes.isErr:
        raiseCow(sRes.error)
      yield (cur.key(), sRes.value)
      discard cur.next()
  finally:
    cur.close()

# --- WriteBatch map-like operators -------------------------------------------

proc `[]=`*(b: var WriteBatch, key: string, val: string) {.inline, gcsafe, raises: [].} =
  ## Stages a `Put` of string `val` under `key` in `b`.
  b.put(key, val)

proc `[]=`*(b: var WriteBatch, key: uint64, val: string) {.inline, gcsafe, raises: [].} =
  ## Stages a `Put` of string `val` under big-endian `uint64` `key` in `b`.
  b.put(key, val)

proc `[]=`*(b: var WriteBatch, key: int64, val: string) {.inline, gcsafe, raises: [].} =
  ## Stages a `Put` of string `val` under signed `int64` `key` in `b`.
  b.put(key, val)

proc `[]=`*(b: var WriteBatch, key: string, val: openArray[byte]) {.inline, gcsafe, raises: [].} =
  ## Stages a `Put` of raw bytes `val` under `key` in `b`.
  b.put(key, val)

proc `[]=`*(b: var WriteBatch, key: uint64, val: openArray[byte]) {.inline, gcsafe, raises: [].} =
  ## Stages a `Put` of raw bytes `val` under big-endian `uint64` `key` in `b`.
  b.put(key, val)

proc `[]=`*(b: var WriteBatch, key: int64, val: openArray[byte]) {.inline, gcsafe, raises: [].} =
  ## Stages a `Put` of raw bytes `val` under signed `int64` `key` in `b`.
  b.put(key, val)

proc delete*(b: var WriteBatch, key: string) {.inline, gcsafe, raises: [].} =
  ## Stages a `Del` of `key` in `b`.
  b.del(key)

proc delete*(b: var WriteBatch, key: uint64) {.inline, gcsafe, raises: [].} =
  ## Stages a `Del` of big-endian `uint64` `key` in `b`.
  b.del(key)

proc delete*(b: var WriteBatch, key: int64) {.inline, gcsafe, raises: [].} =
  ## Stages a `Del` of signed `int64` `key` in `b`.
  b.del(key)

# --- VolumeTx map-like operators ---------------------------------------------

proc `[]=`*(tx: VolumeTx, key: string, val: string) {.inline, gcsafe, raises: [].} =
  ## Stages string `val` under `key` inside `tx`.
  tx.put(key, val)

proc `[]=`*(tx: VolumeTx, key: uint64, val: string) {.inline, gcsafe, raises: [].} =
  ## Stages string `val` under big-endian `uint64` `key` inside `tx`.
  tx.put(key, val)

proc `[]=`*(tx: VolumeTx, key: int64, val: string) {.inline, gcsafe, raises: [].} =
  ## Stages string `val` under signed `int64` `key` inside `tx`.
  tx.put(key, val)

proc `[]=`*(tx: VolumeTx, key: string, val: openArray[byte]) {.inline, gcsafe, raises: [].} =
  ## Stages raw bytes `val` under `key` inside `tx`.
  tx.put(key, val)

proc `[]=`*(tx: VolumeTx, key: uint64, val: openArray[byte]) {.inline, gcsafe, raises: [].} =
  ## Stages raw bytes `val` under big-endian `uint64` `key` inside `tx`.
  tx.put(key, val)

proc `[]=`*(tx: VolumeTx, key: int64, val: openArray[byte]) {.inline, gcsafe, raises: [].} =
  ## Stages raw bytes `val` under signed `int64` `key` inside `tx`.
  tx.put(key, val)

proc `[]`*(tx: VolumeTx, key: string): string {.gcsafe, raises: [CowException].} =
  ## Reads `key` as a string inside `tx` (recording `key` in `tx`'s read-set).
  let r = tx.readString(key)
  if r.isErr:
    raiseCow(r.error)
  r.value

proc `[]`*(tx: VolumeTx, key: uint64): string {.gcsafe, raises: [CowException].} =
  ## Reads big-endian `uint64` `key` as a string inside `tx`.
  let r = tx.readString(key)
  if r.isErr:
    raiseCow(r.error)
  r.value

proc `[]`*(tx: VolumeTx, key: int64): string {.gcsafe, raises: [CowException].} =
  ## Reads signed `int64` `key` as a string inside `tx`.
  let r = tx.readString(key)
  if r.isErr:
    raiseCow(r.error)
  r.value

proc getOrDefault*(
    tx: VolumeTx, key: string, default = ""
): string {.gcsafe, raises: [CowException].} =
  ## Reads `key` inside `tx`, returning `default` if absent (`cowNotFound`).
  let r = tx.readString(key)
  if r.isErr:
    if r.error.kind == cowNotFound:
      return default
    raiseCow(r.error)
  r.value

proc getOrDefault*(
    tx: VolumeTx, key: uint64, default = ""
): string {.gcsafe, raises: [CowException].} =
  tx.getOrDefault(cowKey(key), default)

proc getOrDefault*(
    tx: VolumeTx, key: int64, default = ""
): string {.gcsafe, raises: [CowException].} =
  tx.getOrDefault(cowKey(key), default)

proc contains*(tx: VolumeTx, key: string): bool {.gcsafe, raises: [CowException].} =
  ## Returns `true` if `key` exists inside `tx` (recording `key` in read-set).
  unwrapOrRaise(tx.exists(key))

proc contains*(tx: VolumeTx, key: uint64): bool {.gcsafe, raises: [CowException].} =
  unwrapOrRaise(tx.exists(key))

proc contains*(tx: VolumeTx, key: int64): bool {.gcsafe, raises: [CowException].} =
  unwrapOrRaise(tx.exists(key))

proc delete*(tx: VolumeTx, key: string) {.inline, gcsafe, raises: [].} =
  ## Stages deletion of `key` inside `tx`.
  tx.del(key)

proc delete*(tx: VolumeTx, key: uint64) {.inline, gcsafe, raises: [].} =
  tx.del(key)

proc delete*(tx: VolumeTx, key: int64) {.inline, gcsafe, raises: [].} =
  tx.del(key)

# --- Collection[T] map-like operators & iterators ----------------------------

proc `[]=`*[T](
    col: Collection[T], pk: string, val: T
) {.gcsafe, raises: [CowException].} =
  ## Stores typed record `val` under primary key `pk`, updating all secondary
  ## indexes atomically and raising `CowException` on error.
  let r = col.put(pk, val)
  if r.isErr:
    raiseCow(r.error)

proc `[]`*[T](col: Collection[T], pk: string): T {.gcsafe, raises: [CowException].} =
  ## Atomically reads and decodes typed record `pk`, raising `CowException` if
  ## absent or corrupted.
  let r = col.get(pk)
  if r.isErr:
    raiseCow(r.error)
  r.value

proc `[]`*[T](col: Collection[T], snap: SnapId, pk: string): T {.gcsafe, raises: [CowException].} =
  ## Reads and decodes typed record `pk` as it was inside frozen MVCC snapshot
  ## `snap`, raising `CowException` if absent or corrupted.
  let r = col.getAt(snap, pk)
  if r.isErr:
    raiseCow(r.error)
  r.value

proc getOrDefault*[T](
    col: Collection[T], pk: string, default: T
): T {.gcsafe, raises: [CowException].} =
  ## Reads typed record `pk`, returning `default` if absent (`cowNotFound`).
  ## Real errors (`cowBitRot`, `cowCodec`, `cowClosed`) still raise `CowException`.
  let r = col.get(pk)
  if r.isErr:
    if r.error.kind == cowNotFound:
      return default
    raiseCow(r.error)
  r.value

proc contains*[T](col: Collection[T], pk: string): bool {.inline, gcsafe, raises: [].} =
  ## Returns `true` if primary key `pk` exists in `col` (`pk in col`).
  col.exists(pk)

proc len*[T](col: Collection[T]): int {.gcsafe, raises: [CowException].} =
  ## Returns the number of records in `col`.
  unwrapOrRaise(col.count())

proc delete*[T](col: Collection[T], pk: string) {.gcsafe, raises: [CowException].} =
  ## Deletes primary key `pk` and its secondary index entries (no-op if absent).
  let r = col.del(pk)
  if r.isErr:
    raiseCow(r.error)

iterator pairs*[T](col: Collection[T]): tuple[key: string, val: T] {.raises: [CowException].} =
  ## Streams `(pk, record)` pairs in `col` lazily in sorted primary-key order
  ## over an O(1) MVCC snapshot cursor (releases cursor cleanly on `break`).
  let cur = unwrapOrRaise(col.openPrimaryCursor())
  defer:
    cur.close()
  while cur.valid():
    let val = unwrapOrRaise(cur.read())
    yield (cur.key(), val)
    discard cur.next()

iterator prefix*[T](
    col: Collection[T], pfx: string, reverse = false
): tuple[key: string, val: T] {.raises: [CowException].} =
  ## Streams the `(pk, record)` pairs of `col` whose primary key starts with
  ## `pfx`, in primary-key order (descending with `reverse = true`), over an
  ## O(1) MVCC snapshot cursor (releases the cursor cleanly on `break`).
  let cur = unwrapOrRaise(col.openPrimaryPrefixCursor(pfx, reverse = reverse))
  defer:
    cur.close()
  while cur.valid():
    let val = unwrapOrRaise(cur.read())
    yield (cur.key(), val)
    discard cur.next()

# --- SegmentStore convenience operators --------------------------------------

proc `[]`*(
    s: SegmentStore, loc: SegmentLoc
): string {.gcsafe, raises: [CowException].} =
  ## Reads the CRC32-verified record at `loc` as a string, raising `CowException`
  ## on missing segment, bad bounds, or bit-rot.
  let r = s.readString(loc)
  if r.isErr:
    raiseCow(r.error)
  r.value

iterator records*(
    s: SegmentStore, segId: uint64, startOffset = 0'u32
): tuple[loc: SegmentLoc, data: seq[byte]] {.raises: [CowException].} =
  ## Streams the CRC32-verified records of segment `segId` through a
  ## `SegmentCursor` (no store lock is held while the loop body runs), and
  ## raises `CowException` if the cursor stops on an error. A torn tail of an
  ## unsealed segment ends the loop without an error.
  let cur = unwrapOrRaise(s.openSegmentCursor(segId, startOffset))
  defer:
    cur.close()
  while cur.valid():
    yield (cur.loc(), cur.data())
    discard cur.next()
  unwrapOrRaise(cur.status())
