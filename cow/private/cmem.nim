## Libc-backed off-GC shared memory primitives (`cow/private/cmem.nim`).
##
## Under Nim's default ARC/ORC thread-local allocator (without `-d:useMalloc`),
## `allocShared` / `createShared` / `seq` / `string` are bound to the creating
## thread's TLS `MemRegion`; freeing them from another thread after the creator
## exits crashes or leaks. All cross-thread shared structures inside `nim-cow`
## (`BlockArena`, persistent CoW `BTree` nodes/keys, `VolumeState` buffers and
## locks) therefore allocate directly through libc `malloc`/`calloc`/`realloc`/
## `free`, guaranteeing zero thread-local GC heap ownership regardless of
## compiler allocator flags.

{.push raises: [].}

proc cMallocRaw(size: csize_t): pointer {.importc: "malloc", header: "<stdlib.h>".}
proc cCallocRaw(nmemb, size: csize_t): pointer {.importc: "calloc", header: "<stdlib.h>".}
proc cReallocRaw(p: pointer, size: csize_t): pointer {.importc: "realloc", header: "<stdlib.h>".}
proc cFreeRaw(p: pointer) {.importc: "free", header: "<stdlib.h>".}
proc cMemcmp(a, b: pointer, n: csize_t): cint {.importc: "memcmp", header: "<string.h>".}

proc cTryMalloc*(size: int): pointer {.inline, gcsafe.} =
  if size <= 0:
    return nil
  cMallocRaw(csize_t(size))

proc cTryCalloc*(nmemb, size: int): pointer {.inline, gcsafe.} =
  if nmemb <= 0 or size <= 0:
    return nil
  cCallocRaw(csize_t(nmemb), csize_t(size))

proc cMalloc*(size: int): pointer {.inline, gcsafe.} =
  if size <= 0:
    return nil
  result = cMallocRaw(csize_t(size))
  if result.isNil:
    raise newException(OutOfMemDefect, "nim-cow: libc malloc failed")

proc cCalloc*(nmemb, size: int): pointer {.inline, gcsafe.} =
  if nmemb <= 0 or size <= 0:
    return nil
  result = cCallocRaw(csize_t(nmemb), csize_t(size))
  if result.isNil:
    raise newException(OutOfMemDefect, "nim-cow: libc calloc failed")

proc cRealloc*(p: pointer, size: int): pointer {.inline, gcsafe.} =
  if size <= 0:
    if not p.isNil:
      cFreeRaw(p)
    return nil
  result = cReallocRaw(p, csize_t(size))
  if result.isNil:
    raise newException(OutOfMemDefect, "nim-cow: libc realloc failed")

proc cFree*(p: pointer) {.inline, gcsafe.} =
  if not p.isNil:
    cFreeRaw(p)

# --- Raw libc-owned byte slice (explicit lifetime) ---------------------------

type
  CBytes* = object
    data*: ptr UncheckedArray[byte]
    len*: int

proc initCBytes*(s: string): CBytes {.inline, gcsafe.} =
  result.len = s.len
  if s.len > 0:
    result.data = cast[ptr UncheckedArray[byte]](cMalloc(s.len))
    copyMem(result.data, unsafeAddr s[0], s.len)

proc initCBytes*(b: openArray[byte]): CBytes {.inline, gcsafe.} =
  result.len = b.len
  if b.len > 0:
    result.data = cast[ptr UncheckedArray[byte]](cMalloc(b.len))
    copyMem(result.data, unsafeAddr b[0], b.len)

proc cloneCBytes*(cb: CBytes): CBytes {.inline, gcsafe.} =
  result.len = cb.len
  if cb.len > 0 and not cb.data.isNil:
    result.data = cast[ptr UncheckedArray[byte]](cMalloc(cb.len))
    copyMem(result.data, cb.data, cb.len)

proc freeCBytes*(cb: var CBytes) {.inline, gcsafe.} =
  if not cb.data.isNil:
    cFree(cb.data)
    cb.data = nil
  cb.len = 0

proc toString*(cb: CBytes): string {.inline, gcsafe.} =
  result = newString(cb.len)
  if cb.len > 0 and not cb.data.isNil:
    copyMem(addr result[0], cb.data, cb.len)

proc toBytesSeq*(cb: CBytes): seq[byte] {.inline, gcsafe.} =
  result = newSeq[byte](cb.len)
  if cb.len > 0 and not cb.data.isNil:
    copyMem(addr result[0], cb.data, cb.len)

proc cmpCBytes*(a, b: CBytes): int {.inline, gcsafe.} =
  let minLen = min(a.len, b.len)
  if minLen > 0:
    let c = cMemcmp(a.data, b.data, csize_t(minLen))
    if c != 0:
      return int(c)
  cmp(a.len, b.len)

proc cmpCBytesStr*(a: CBytes, b: string): int {.inline, gcsafe.} =
  let minLen = min(a.len, b.len)
  if minLen > 0:
    let c = cMemcmp(a.data, unsafeAddr b[0], csize_t(minLen))
    if c != 0:
      return int(c)
  cmp(a.len, b.len)

proc eqCBytesStr*(a: CBytes, b: string): bool {.inline, gcsafe.} =
  a.len == b.len and (a.len == 0 or cMemcmp(a.data, unsafeAddr b[0], csize_t(a.len)) == 0)

# --- Growable libc-owned byte buffer (explicit lifetime) ---------------------

type
  CBuf* = object
    data*: ptr UncheckedArray[byte]
    len*: int
    cap*: int

proc reserve*(b: var CBuf, needed: int) {.gcsafe.} =
  if needed <= b.cap:
    return
  var newCap = if b.cap == 0: 64 else: b.cap
  while newCap < needed:
    if newCap > high(int) div 2:
      newCap = needed
      break
    newCap = newCap * 2
  b.data = cast[ptr UncheckedArray[byte]](cRealloc(b.data, newCap))
  b.cap = newCap

proc addByte*(b: var CBuf, v: byte) {.inline, gcsafe.} =
  if b.len + 1 > b.cap:
    b.reserve(b.len + 1)
  b.data[b.len] = v
  inc b.len

proc addRaw*(b: var CBuf, src: pointer, n: int) {.inline, gcsafe.} =
  if n <= 0:
    return
  if b.len + n > b.cap:
    b.reserve(b.len + n)
  copyMem(addr b.data[b.len], src, n)
  b.len += n

proc addBytes*(b: var CBuf, src: openArray[byte]) {.inline, gcsafe.} =
  if src.len > 0:
    b.addRaw(unsafeAddr src[0], src.len)

proc addStr*(b: var CBuf, s: string) {.inline, gcsafe.} =
  if s.len > 0:
    b.addRaw(unsafeAddr s[0], s.len)

proc setLen*(b: var CBuf, n: int) {.inline, gcsafe.} =
  if n > b.cap:
    b.reserve(n)
  b.len = max(0, n)

proc clear*(b: var CBuf) {.inline, gcsafe.} =
  b.len = 0

proc freeBuf*(b: var CBuf) {.inline, gcsafe.} =
  if not b.data.isNil:
    cFree(b.data)
    b.data = nil
  b.len = 0
  b.cap = 0

proc toSeq*(b: CBuf): seq[byte] {.inline, gcsafe.} =
  result = newSeq[byte](b.len)
  if b.len > 0 and not b.data.isNil:
    copyMem(addr result[0], b.data, b.len)

template asOpenArray*(b: CBuf): openArray[byte] =
  if b.len > 0:
    b.data.toOpenArray(0, b.len - 1)
  else:
    default(array[0, byte]).toOpenArray(0, -1)

# --- Growable libc-owned vector for POD / C-owned structs --------------------

type
  CVec*[T] = object
    data*: ptr UncheckedArray[T]
    len*: int
    cap*: int

proc reserve*[T](v: var CVec[T], needed: int) {.gcsafe.} =
  if needed <= v.cap:
    return
  var newCap = if v.cap == 0: 16 else: v.cap
  while newCap < needed:
    if newCap > high(int) div 2:
      newCap = needed
      break
    newCap = newCap * 2
  if newCap > high(int) div sizeof(T):
    raise newException(OutOfMemDefect, "nim-cow: CVec overflow")
  let byteCap = newCap * sizeof(T)
  let p = cast[ptr UncheckedArray[T]](cRealloc(v.data, byteCap))
  if newCap > v.cap:
    zeroMem(addr p[v.cap], (newCap - v.cap) * sizeof(T))
  v.data = p
  v.cap = newCap

proc add*[T](v: var CVec[T], item: T) {.inline, gcsafe.} =
  let val = item
  if v.len + 1 > v.cap:
    v.reserve(v.len + 1)
  v.data[v.len] = val
  inc v.len

proc pop*[T](v: var CVec[T]): T {.inline, gcsafe.} =
  dec v.len
  result = v.data[v.len]

proc clear*[T](v: var CVec[T]) {.inline, gcsafe.} =
  v.len = 0

proc freeVec*[T](v: var CVec[T]) {.inline, gcsafe.} =
  if not v.data.isNil:
    cFree(v.data)
    v.data = nil
  v.len = 0
  v.cap = 0

template `[]`*[T](v: CVec[T], idx: int): var T =
  v.data[idx]

template `[]=`*[T](v: var CVec[T], idx: int, val: T) =
  v.data[idx] = val

# --- Thread-local active hook/mux re-entrancy stack (zero GC heap) -----------

const MaxTlsHookStack* = 64

type
  TlsHookEntry = object
    raw: pointer
    counted: bool

var
  gTlsHookEntries {.threadvar.}: array[MaxTlsHookStack, TlsHookEntry]
  gTlsHookLen {.threadvar.}: int

proc tlsPushHookRaw*(p: pointer, counted = true) {.inline, gcsafe.} =
  if gTlsHookLen < MaxTlsHookStack:
    gTlsHookEntries[gTlsHookLen] = TlsHookEntry(raw: p, counted: counted)
  inc gTlsHookLen

proc tlsPopHookRaw*() {.inline, gcsafe.} =
  if gTlsHookLen > 0:
    dec gTlsHookLen

proc tlsCountHookRaw*(p: pointer): int {.inline, gcsafe.} =
  ## Counts only entries that hold an active hook/op reservation for `p`.
  let n = min(gTlsHookLen, MaxTlsHookStack)
  for i in 0 ..< n:
    if gTlsHookEntries[i].raw == p and gTlsHookEntries[i].counted:
      inc result

proc tlsInHookRaw*(p: pointer): bool {.inline, gcsafe.} =
  ## Returns true if the current thread is inside ANY hook or external mux scope
  ## for `p` (whether or not it holds an `activeHookCalls` reservation).
  let n = min(gTlsHookLen, MaxTlsHookStack)
  for i in 0 ..< n:
    if gTlsHookEntries[i].raw == p:
      return true
  false

var
  gTlsIterEntries {.threadvar.}: array[MaxTlsHookStack, pointer]
  gTlsIterLen {.threadvar.}: int

proc tlsPushIterRaw*(p: pointer) {.inline, gcsafe.} =
  if gTlsIterLen < MaxTlsHookStack:
    gTlsIterEntries[gTlsIterLen] = p
  inc gTlsIterLen

proc tlsPopIterRaw*() {.inline, gcsafe.} =
  if gTlsIterLen > 0:
    dec gTlsIterLen

proc tlsCountIterRaw*(p: pointer): int {.inline, gcsafe.} =
  let n = min(gTlsIterLen, MaxTlsHookStack)
  for i in 0 ..< n:
    if gTlsIterEntries[i] == p:
      inc result
