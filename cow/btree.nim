## Libc-backed persistent path-copying Copy-on-Write B-tree (`cow/btree.nim`).
##
## * Zero external dependencies and zero thread-local Nim GC heap ownership for
##   `BTree[string, V]` (nodes and byte keys allocate directly through libc
##   `calloc`/`malloc`/`free`, one contiguous allocation per node).
## * True **O(1) snapshots and clones**: `=copy` / `=dup` / `cloneShallow` only
##   atomically increment the root node's reference count.
## * Mutations path-copy only shared nodes (`refCount > 1`) in O(log N), with
##   optional value retain/release hooks for external arena refcounting.
## * O(log N) lookup/insert/delete, O(log N + K) ascending/descending range and
##   prefix scans, and memory-safe `BTreeCursor` (retains an immutable root
##   snapshot so mutating or clearing the tree never causes use-after-free).

{.push raises: [].}

import std/atomics
import ./private/cmem

when not (defined(gcArc) or defined(gcOrc) or defined(gcAtomicArc)):
  {.error: "nim-cow requires --mm:orc, --mm:arc, or --mm:atomicArc (--mm:refc is unsupported)".}

const
  BTreeOrder* = 16
    ## Minimum degree `t`: each non-root node holds `[t - 1, 2*t - 1]` keys
    ## (`15 .. 31` keys) and up to `32` children.
  BTreeMaxKeys = 2 * BTreeOrder - 1

type
  BTreeValHook*[V] = proc(ctx: pointer, v: V) {.gcsafe, raises: [].}
    ## Optional callback invoked when a persistent CoW path-copy duplicates a
    ## value reference (`onRetain`) or when a dead node releases one (`onRelease`).

  BTreeNodeObj*[K, V] = object
    refCount: Atomic[int32]
    leaf: bool
    nKeys: uint8
    when K is string:
      keys: array[BTreeMaxKeys, CBytes]
    else:
      keys: array[BTreeMaxKeys, K]
    vals: array[BTreeMaxKeys, V]
    children: array[BTreeMaxKeys + 1, ptr BTreeNodeObj[K, V]]

  BTreeNode*[K, V] = ptr BTreeNodeObj[K, V]

  BTree*[K, V] = object
    ## Persistent Copy-on-Write ordered map (`<` defines key order).
    ## Copying a `BTree` is O(1); mutating a shared tree path-copies only the
    ## modified root-to-leaf path in O(log N).
    root*: BTreeNode[K, V]
    count: int

  BTreePathFrame[K, V] = object
    node: BTreeNode[K, V]
    idx: int

  BTreeCursor*[K, V] = object
    ## O(log N) seekable, bidirectional cursor over an immutable CoW snapshot
    ## of a `BTree`. Retains the root node until `close()` or destruction.
    root: BTreeNode[K, V]
    stack: seq[BTreePathFrame[K, V]]
    valid*: bool
    ownsRoot: bool

# --- Key storage helpers (libc CBytes for `string`, direct for generic K) ----

proc storeKey[K](k: K): auto {.inline, gcsafe.} =
  when K is string:
    initCBytes(k)
  else:
    k

proc cloneStoredKey[K](sk: auto): auto {.inline, gcsafe.} =
  when K is string:
    cloneCBytes(sk)
  else:
    sk

proc freeStoredKey[K](sk: var auto) {.inline, gcsafe.} =
  when K is string:
    freeCBytes(sk)
  else:
    {.cast(gcsafe).}:
      `=destroy`(sk)
    wasMoved(sk)

proc moveStoredKey[K](sk: var auto): auto {.inline, gcsafe.} =
  when K is string:
    result = sk
    sk.data = nil
    sk.len = 0
  else:
    move(sk)

proc readStoredKey[K](sk: auto): K {.inline, gcsafe.} =
  when K is string:
    sk.toString()
  else:
    sk

proc keyLess[K](sk: auto, target: K): bool {.inline, gcsafe.} =
  when K is string:
    cmpCBytesStr(sk, target) < 0
  else:
    sk < target

proc keyGreater[K](sk: auto, target: K): bool {.inline, gcsafe.} =
  when K is string:
    cmpCBytesStr(sk, target) > 0
  else:
    target < sk

proc lowerBound[K, V](n: BTreeNode[K, V], key: K): int {.inline, gcsafe.} =
  ## First index `i` in `0 .. int(n.nKeys)` with `not (n.keys[i] < key)`.
  var lo = 0
  var hi = int(n.nKeys)
  while lo < hi:
    let mid = lo + ((hi - lo) shr 1)
    if keyLess[K](n.keys[mid], key):
      lo = mid + 1
    else:
      hi = mid
  lo

# --- Node allocation, reference counting, and path-copying -------------------

proc newNode[K, V](leaf: bool): BTreeNode[K, V] {.gcsafe.} =
  result = cast[BTreeNode[K, V]](cCalloc(1, sizeof(BTreeNodeObj[K, V])))
  result.refCount.store(1'i32, moRelaxed)
  result.leaf = leaf
  result.nKeys = 0'u8

proc retainNode*[K, V](n: BTreeNode[K, V]) {.inline, gcsafe.} =
  if not n.isNil:
    discard n.refCount.fetchAdd(1'i32, moRelaxed)

proc releaseNodeCow*[K, V](
    n: BTreeNode[K, V], ctx: pointer, onRelease: BTreeValHook[V]
) {.gcsafe.} =
  if n.isNil:
    return
  let prev = n.refCount.fetchSub(1'i32, moAcquireRelease)
  if prev > 1'i32:
    return
  let nk = int(n.nKeys)
  if not n.leaf:
    for i in 0 .. nk:
      releaseNodeCow(n.children[i], ctx, onRelease)
  for i in 0 ..< nk:
    freeStoredKey[K](n.keys[i])
    if not onRelease.isNil:
      onRelease(ctx, n.vals[i])
    {.cast(gcsafe).}:
      `=destroy`(n.vals[i])
  cFree(n)

proc releaseNode*[K, V](n: BTreeNode[K, V]) {.inline, gcsafe.} =
  releaseNodeCow[K, V](n, nil, nil)

proc freeEmptyNode[K, V](n: BTreeNode[K, V]) {.inline, gcsafe.} =
  ## Frees a uniquely-owned node whose entries/children have already been moved out.
  if not n.isNil:
    n.nKeys = 0'u8
    cFree(n)

proc ensureUnique[K, V](
    n: BTreeNode[K, V],
    ctx: pointer,
    onRetain: BTreeValHook[V],
    onRelease: BTreeValHook[V],
): BTreeNode[K, V] {.gcsafe.} =
  ## If `n` is uniquely owned (`refCount == 1`), returns `n` in O(1).
  ## Otherwise clones `n` into a fresh node (`refCount = 1`), retaining its
  ## values and child pointers, and releases one ref on `n`.
  if n.isNil or n.refCount.load(moAcquire) <= 1'i32:
    return n
  let nk = int(n.nKeys)
  result = newNode[K, V](n.leaf)
  result.nKeys = n.nKeys
  for i in 0 ..< nk:
    result.keys[i] = cloneStoredKey[K](n.keys[i])
    result.vals[i] = n.vals[i]
    if not onRetain.isNil:
      onRetain(ctx, result.vals[i])
  if not n.leaf:
    for i in 0 .. nk:
      let ch = n.children[i]
      result.children[i] = ch
      retainNode(ch)
  releaseNodeCow(n, ctx, onRelease)

# --- Value semantics & lifecycle hooks ---------------------------------------

proc `=destroy`*[K, V](t: BTree[K, V]) =
  releaseNode(t.root)

proc `=sink`*[K, V](dest: var BTree[K, V], src: BTree[K, V]) =
  releaseNode(dest.root)
  dest.root = src.root
  dest.count = src.count

proc `=copy`*[K, V](dest: var BTree[K, V], src: BTree[K, V]) =
  if dest.root == src.root:
    dest.count = src.count
    return
  retainNode(src.root)
  releaseNode(dest.root)
  dest.root = src.root
  dest.count = src.count

proc `=dup`*[K, V](src: BTree[K, V]): BTree[K, V] =
  retainNode(src.root)
  BTree[K, V](root: src.root, count: src.count)

proc initBTree*[K, V](): BTree[K, V] =
  ## Creates an empty persistent CoW `BTree`.
  BTree[K, V](root: nil, count: 0)

func len*[K, V](t: BTree[K, V]): int {.inline.} =
  ## Returns the number of entries in `t` in O(1).
  t.count

proc clearCow*[K, V](
    t: var BTree[K, V], ctx: pointer, onRelease: BTreeValHook[V]
) {.gcsafe.} =
  ## Clears `t`, invoking `onRelease` only for entries in nodes whose refCount hits 0.
  let oldRoot = t.root
  t.root = nil
  t.count = 0
  releaseNodeCow(oldRoot, ctx, onRelease)

proc clear*[K, V](t: var BTree[K, V]) =
  ## Removes all entries from `t` in O(1) if shared or O(N) if uniquely owned.
  clearCow(t, nil, nil)

proc cloneShallow*[K, V](t: BTree[K, V]): BTree[K, V] {.inline, gcsafe.} =
  ## Returns an O(1) Copy-on-Write snapshot of `t` (increments root refCount).
  retainNode(t.root)
  BTree[K, V](root: t.root, count: t.count)

func prefixStop*(prefix: string): tuple[hasStop: bool, stop: string] =
  ## Computes the exclusive upper bound `prefix++` for half-open prefix range
  ## `[prefix, stop)`. If `prefix` is empty or all `0xFF` bytes, `hasStop` is
  ## `false` (open-ended upper bound).
  if prefix.len == 0:
    return (false, "")
  var s = prefix
  var i = s.len - 1
  while i >= 0:
    let b = uint8(s[i])
    if b != 0xFF'u8:
      s[i] = char(b + 1'u8)
      s.setLen(i + 1)
      return (true, s)
    dec i
  (false, "")

# --- Point lookups -----------------------------------------------------------

proc tryGetImpl[K, V](
    t: BTree[K, V], key: K, val: var V, shared: var bool, checkSharing: static bool
): bool {.gcsafe.} =
  var cur = t.root
  while not cur.isNil:
    when checkSharing:
      if cur.refCount.load(moAcquire) > 1'i32:
        shared = true
    let i = lowerBound(cur, key)
    if i < int(cur.nKeys) and not keyGreater[K](cur.keys[i], key):
      val = cur.vals[i]
      return true
    if cur.leaf:
      return false
    cur = cur.children[i]
  false

proc tryGet*[K, V](t: BTree[K, V], key: K, val: var V): bool {.inline, gcsafe.} =
  ## Looks up `key` in O(log N). If found, writes its value to `val` and returns `true`.
  var unused: bool
  tryGetImpl(t, key, val, unused, false)

proc tryGetCow*[K, V](
    t: BTree[K, V], key: K, val: var V, shared: var bool
): bool {.inline, gcsafe.} =
  ## Also reports whether writing this entry would copy a shared path,
  ## retaining an extra reference to its old value.
  shared = false
  tryGetImpl(t, key, val, shared, true)

proc contains*[K, V](t: BTree[K, V], key: K): bool {.gcsafe.} =
  ## Returns `true` if `key` exists in `t` in O(log N).
  var cur = t.root
  while not cur.isNil:
    let i = lowerBound(cur, key)
    if i < int(cur.nKeys) and not keyGreater[K](cur.keys[i], key):
      return true
    if cur.leaf:
      return false
    cur = cur.children[i]
  false

proc getOrDefault*[K, V](t: BTree[K, V], key: K): V {.gcsafe.} =
  ## Returns the value for `key` or `default(V)` if absent.
  var v: V
  if t.tryGet(key, v):
    return v
  default(V)

# --- Path-copying CoW insertion & in-place update preparation ----------------

proc ensurePathUniqueCow*[K, V](
    t: var BTree[K, V],
    key: K,
    ctx: pointer,
    onRetain: BTreeValHook[V],
    onRelease: BTreeValHook[V],
): bool {.gcsafe.} =
  ## Path-copies every shared node along the lookup path for `key` so that
  ## `key`'s owning node has `refCount == 1` (and any snapshot sharing the old
  ## node retains its own `logicalRefs` via `onRetain`). Returns `true` if `key`
  ## exists in `t`.
  if t.root.isNil:
    return false
  t.root = ensureUnique(t.root, ctx, onRetain, onRelease)
  var cur = t.root
  while true:
    let i = lowerBound(cur, key)
    if i < int(cur.nKeys) and not keyGreater[K](cur.keys[i], key):
      return true
    if cur.leaf:
      return false
    cur.children[i] = ensureUnique(cur.children[i], ctx, onRetain, onRelease)
    cur = cur.children[i]

proc splitChild[K, V](
    parent: BTreeNode[K, V],
    idx: int,
    ctx: pointer,
    onRetain: BTreeValHook[V],
    onRelease: BTreeValHook[V],
) {.gcsafe.} =
  ## Splits full child `parent.children[idx]` (`parent` must already be unique).
  parent.children[idx] = ensureUnique(parent.children[idx], ctx, onRetain, onRelease)
  let full = parent.children[idx]
  let right = newNode[K, V](full.leaf)
  let mid = BTreeOrder - 1
  let fullN = int(full.nKeys)

  let midKey = moveStoredKey[K](full.keys[mid])
  let midVal = move(full.vals[mid])

  let rightN = fullN - (mid + 1)
  for j in 0 ..< rightN:
    let srcIdx = mid + 1 + j
    right.keys[j] = moveStoredKey[K](full.keys[srcIdx])
    right.vals[j] = move(full.vals[srcIdx])
  right.nKeys = uint8(rightN)
  full.nKeys = uint8(mid)

  if not full.leaf:
    for j in 0 .. rightN:
      let srcIdx = mid + 1 + j
      right.children[j] = full.children[srcIdx]
      full.children[srcIdx] = nil

  let pN = int(parent.nKeys)
  var j = pN
  while j > idx:
    parent.keys[j] = moveStoredKey[K](parent.keys[j - 1])
    parent.vals[j] = move(parent.vals[j - 1])
    dec j
  parent.keys[idx] = midKey
  parent.vals[idx] = midVal

  j = pN + 1
  while j > idx + 1:
    parent.children[j] = parent.children[j - 1]
    dec j
  parent.children[idx + 1] = right
  parent.nKeys = uint8(pN + 1)

proc insertNonFullCow[K, V](
    node: BTreeNode[K, V],
    key: K,
    val: V,
    replacedVal: var V,
    ctx: pointer,
    onRetain: BTreeValHook[V],
    onRelease: BTreeValHook[V],
): bool {.gcsafe.} =
  ## Inserts or updates `(key, val)` in uniquely-owned `node`.
  ## Returns `true` if `key` existed (storing old value in `replacedVal`).
  var cur = node
  while true:
    let nk = int(cur.nKeys)
    let i = lowerBound(cur, key)
    if i < nk and not keyGreater[K](cur.keys[i], key):
      replacedVal = move(cur.vals[i])
      cur.vals[i] = val
      return true
    if cur.leaf:
      var j = nk
      while j > i:
        cur.keys[j] = moveStoredKey[K](cur.keys[j - 1])
        cur.vals[j] = move(cur.vals[j - 1])
        dec j
      cur.keys[i] = storeKey[K](key)
      cur.vals[i] = val
      cur.nKeys = uint8(nk + 1)
      return false
    var childIdx = i
    if int(cur.children[childIdx].nKeys) == BTreeMaxKeys:
      splitChild(cur, childIdx, ctx, onRetain, onRelease)
      if not keyGreater[K](cur.keys[childIdx], key):
        if not keyLess[K](cur.keys[childIdx], key):
          replacedVal = move(cur.vals[childIdx])
          cur.vals[childIdx] = val
          return true
        inc childIdx
    cur.children[childIdx] = ensureUnique(cur.children[childIdx], ctx, onRetain, onRelease)
    cur = cur.children[childIdx]

proc putCow*[K, V](
    t: var BTree[K, V],
    key: K,
    val: V,
    replacedVal: var V,
    ctx: pointer,
    onRetain: BTreeValHook[V],
    onRelease: BTreeValHook[V],
): bool {.gcsafe.} =
  ## Persistent CoW insert/overwrite. Returns `true` if `key` already existed
  ## and writes the previous value to `replacedVal` (caller owns releasing it).
  if t.root.isNil:
    let r = newNode[K, V](leaf = true)
    r.keys[0] = storeKey[K](key)
    r.vals[0] = val
    r.nKeys = 1'u8
    t.root = r
    t.count = 1
    return false
  t.root = ensureUnique(t.root, ctx, onRetain, onRelease)
  if int(t.root.nKeys) == BTreeMaxKeys:
    let newRoot = newNode[K, V](leaf = false)
    newRoot.children[0] = t.root
    splitChild(newRoot, 0, ctx, onRetain, onRelease)
    t.root = newRoot
  let replaced = insertNonFullCow(t.root, key, val, replacedVal, ctx, onRetain, onRelease)
  if not replaced:
    inc t.count
  replaced

proc put*[K, V](t: var BTree[K, V], key: K, val: V): bool {.gcsafe.} =
  ## Inserts or overwrites `key -> val`. Returns `true` if `key` was replaced.
  var oldVal: V
  putCow(t, key, val, oldVal, nil, nil, nil)

proc `[]=`*[K, V](t: var BTree[K, V], key: K, val: V) {.inline, gcsafe.} =
  discard t.put(key, val)

# --- Path-copying CoW deletion (CLRS top-down borrow/merge) ------------------

proc mergeChildren[K, V](
    node: BTreeNode[K, V],
    idx: int,
    ctx: pointer,
    onRetain: BTreeValHook[V],
    onRelease: BTreeValHook[V],
) {.gcsafe.} =
  node.children[idx] = ensureUnique(node.children[idx], ctx, onRetain, onRelease)
  node.children[idx + 1] = ensureUnique(node.children[idx + 1], ctx, onRetain, onRelease)
  let left = node.children[idx]
  let right = node.children[idx + 1]
  let lN = int(left.nKeys)
  let rN = int(right.nKeys)

  left.keys[lN] = moveStoredKey[K](node.keys[idx])
  left.vals[lN] = move(node.vals[idx])

  for j in 0 ..< rN:
    left.keys[lN + 1 + j] = moveStoredKey[K](right.keys[j])
    left.vals[lN + 1 + j] = move(right.vals[j])

  if not left.leaf:
    for j in 0 .. rN:
      left.children[lN + 1 + j] = right.children[j]
      right.children[j] = nil

  left.nKeys = uint8(lN + 1 + rN)

  let pN = int(node.nKeys)
  for j in idx ..< pN - 1:
    node.keys[j] = moveStoredKey[K](node.keys[j + 1])
    node.vals[j] = move(node.vals[j + 1])
  for j in (idx + 1) ..< pN:
    node.children[j] = node.children[j + 1]
  node.children[pN] = nil
  node.nKeys = uint8(pN - 1)
  freeEmptyNode(right)

proc borrowFromPrev[K, V](
    node: BTreeNode[K, V],
    idx: int,
    ctx: pointer,
    onRetain: BTreeValHook[V],
    onRelease: BTreeValHook[V],
) {.gcsafe.} =
  node.children[idx] = ensureUnique(node.children[idx], ctx, onRetain, onRelease)
  node.children[idx - 1] = ensureUnique(node.children[idx - 1], ctx, onRetain, onRelease)
  let child = node.children[idx]
  let sibling = node.children[idx - 1]
  let cN = int(child.nKeys)
  let sN = int(sibling.nKeys)

  var j = cN
  while j > 0:
    child.keys[j] = moveStoredKey[K](child.keys[j - 1])
    child.vals[j] = move(child.vals[j - 1])
    dec j
  child.keys[0] = moveStoredKey[K](node.keys[idx - 1])
  child.vals[0] = move(node.vals[idx - 1])

  if not child.leaf:
    j = cN + 1
    while j > 0:
      child.children[j] = child.children[j - 1]
      dec j
    child.children[0] = sibling.children[sN]
    sibling.children[sN] = nil

  node.keys[idx - 1] = moveStoredKey[K](sibling.keys[sN - 1])
  node.vals[idx - 1] = move(sibling.vals[sN - 1])
  child.nKeys = uint8(cN + 1)
  sibling.nKeys = uint8(sN - 1)

proc borrowFromNext[K, V](
    node: BTreeNode[K, V],
    idx: int,
    ctx: pointer,
    onRetain: BTreeValHook[V],
    onRelease: BTreeValHook[V],
) {.gcsafe.} =
  node.children[idx] = ensureUnique(node.children[idx], ctx, onRetain, onRelease)
  node.children[idx + 1] = ensureUnique(node.children[idx + 1], ctx, onRetain, onRelease)
  let child = node.children[idx]
  let sibling = node.children[idx + 1]
  let cN = int(child.nKeys)
  let sN = int(sibling.nKeys)

  child.keys[cN] = moveStoredKey[K](node.keys[idx])
  child.vals[cN] = move(node.vals[idx])
  if not child.leaf:
    child.children[cN + 1] = sibling.children[0]

  node.keys[idx] = moveStoredKey[K](sibling.keys[0])
  node.vals[idx] = move(sibling.vals[0])

  for j in 0 ..< sN - 1:
    sibling.keys[j] = moveStoredKey[K](sibling.keys[j + 1])
    sibling.vals[j] = move(sibling.vals[j + 1])
  if not sibling.leaf:
    for j in 0 ..< sN:
      sibling.children[j] = sibling.children[j + 1]
    sibling.children[sN] = nil

  child.nKeys = uint8(cN + 1)
  sibling.nKeys = uint8(sN - 1)

proc fillChild[K, V](
    node: BTreeNode[K, V],
    idx: int,
    ctx: pointer,
    onRetain: BTreeValHook[V],
    onRelease: BTreeValHook[V],
) {.gcsafe.} =
  let nk = int(node.nKeys)
  if idx > 0 and int(node.children[idx - 1].nKeys) >= BTreeOrder:
    borrowFromPrev(node, idx, ctx, onRetain, onRelease)
  elif idx < nk and int(node.children[idx + 1].nKeys) >= BTreeOrder:
    borrowFromNext(node, idx, ctx, onRetain, onRelease)
  else:
    if idx < nk:
      mergeChildren(node, idx, ctx, onRetain, onRelease)
    else:
      mergeChildren(node, idx - 1, ctx, onRetain, onRelease)

proc getPred[K, V](node: BTreeNode[K, V], idx: int): (K, V) {.gcsafe.} =
  var cur = node.children[idx]
  while not cur.leaf:
    cur = cur.children[int(cur.nKeys)]
  let last = int(cur.nKeys) - 1
  (readStoredKey[K](cur.keys[last]), cur.vals[last])

proc getSucc[K, V](node: BTreeNode[K, V], idx: int): (K, V) {.gcsafe.} =
  var cur = node.children[idx + 1]
  while not cur.leaf:
    cur = cur.children[0]
  (readStoredKey[K](cur.keys[0]), cur.vals[0])

proc deleteFromNodeCow[K, V](
    node: BTreeNode[K, V],
    key: K,
    removedVal: var V,
    ctx: pointer,
    onRetain: BTreeValHook[V],
    onRelease: BTreeValHook[V],
): bool {.gcsafe.} =
  ## Precondition: `node` is uniquely owned (`refCount == 1`) and `key` exists
  ## in the subtree rooted at `node`.
  let nk = int(node.nKeys)
  let idx = lowerBound(node, key)
  if idx < nk and not keyGreater[K](node.keys[idx], key):
    removedVal = move(node.vals[idx])
    if node.leaf:
      freeStoredKey[K](node.keys[idx])
      for j in idx ..< nk - 1:
        node.keys[j] = moveStoredKey[K](node.keys[j + 1])
        node.vals[j] = move(node.vals[j + 1])
      node.nKeys = uint8(nk - 1)
      return true
    if int(node.children[idx].nKeys) >= BTreeOrder:
      let (pk, pv) = getPred(node, idx)
      freeStoredKey[K](node.keys[idx])
      node.keys[idx] = storeKey[K](pk)
      node.vals[idx] = pv
      node.children[idx] = ensureUnique(node.children[idx], ctx, onRetain, onRelease)
      var dummy: V
      discard deleteFromNodeCow(node.children[idx], pk, dummy, ctx, onRetain, onRelease)
      return true
    elif int(node.children[idx + 1].nKeys) >= BTreeOrder:
      let (sk, sv) = getSucc(node, idx)
      freeStoredKey[K](node.keys[idx])
      node.keys[idx] = storeKey[K](sk)
      node.vals[idx] = sv
      node.children[idx + 1] = ensureUnique(node.children[idx + 1], ctx, onRetain, onRelease)
      var dummy: V
      discard deleteFromNodeCow(node.children[idx + 1], sk, dummy, ctx, onRetain, onRelease)
      return true
    else:
      # Put `removedVal` back temporarily so `mergeChildren` transfers it into
      # the merged child, where the recursive call extracts it cleanly.
      node.vals[idx] = move(removedVal)
      mergeChildren(node, idx, ctx, onRetain, onRelease)
      return deleteFromNodeCow(node.children[idx], key, removedVal, ctx, onRetain, onRelease)

  if node.leaf:
    return false

  let isLast = (idx == nk)
  if int(node.children[idx].nKeys) < BTreeOrder:
    fillChild(node, idx, ctx, onRetain, onRelease)
  let targetIdx = if isLast and idx > int(node.nKeys): idx - 1 else: idx
  node.children[targetIdx] = ensureUnique(node.children[targetIdx], ctx, onRetain, onRelease)
  return deleteFromNodeCow(node.children[targetIdx], key, removedVal, ctx, onRetain, onRelease)

proc delCow*[K, V](
    t: var BTree[K, V],
    key: K,
    removedVal: var V,
    ctx: pointer,
    onRetain: BTreeValHook[V],
    onRelease: BTreeValHook[V],
): bool {.gcsafe.} =
  ## Persistent CoW deletion. If `key` is absent, returns `false` without
  ## path-copying or mutating the tree. If found, removes `key` and writes its
  ## value to `removedVal` (caller owns releasing it).
  if t.root.isNil or not t.contains(key):
    return false
  t.root = ensureUnique(t.root, ctx, onRetain, onRelease)
  let found = deleteFromNodeCow(t.root, key, removedVal, ctx, onRetain, onRelease)
  if found:
    dec t.count
    if t.root.nKeys == 0'u8:
      let oldRoot = t.root
      if oldRoot.leaf:
        t.root = nil
      else:
        t.root = oldRoot.children[0]
        oldRoot.children[0] = nil
      freeEmptyNode(oldRoot)
  found

proc del*[K, V](t: var BTree[K, V], key: K, removedVal: var V): bool {.gcsafe.} =
  ## Deletes `key` if present, storing its old value in `removedVal`.
  delCow(t, key, removedVal, nil, nil, nil)

proc del*[K, V](t: var BTree[K, V], key: K): bool {.gcsafe.} =
  ## Deletes `key` if present.
  var dummy: V
  delCow(t, key, dummy, nil, nil, nil)

# --- Min / Max & Ordered Range Scans -----------------------------------------

proc minEntry*[K, V](t: BTree[K, V], key: var K, val: var V): bool {.gcsafe.} =
  ## Retrieves the smallest entry in `t` in O(log N).
  if t.root.isNil:
    return false
  var cur = t.root
  while not cur.leaf:
    cur = cur.children[0]
  key = readStoredKey[K](cur.keys[0])
  val = cur.vals[0]
  true

proc maxEntry*[K, V](t: BTree[K, V], key: var K, val: var V): bool {.gcsafe.} =
  ## Retrieves the largest entry in `t` in O(log N).
  if t.root.isNil:
    return false
  var cur = t.root
  while not cur.leaf:
    cur = cur.children[int(cur.nKeys)]
  let last = int(cur.nKeys) - 1
  key = readStoredKey[K](cur.keys[last])
  val = cur.vals[last]
  true

proc walkForward[K, V](
    node: BTreeNode[K, V],
    hasStart: bool,
    startKey: K,
    hasStop: bool,
    stopKey: K,
    limit: int,
    res: var seq[(K, V)],
) {.gcsafe.} =
  if node.isNil:
    return
  if limit > 0 and res.len >= limit:
    return
  let nk = int(node.nKeys)
  let startIdx = if hasStart: lowerBound(node, startKey) else: 0
  for i in startIdx ..< nk:
    if not node.leaf:
      walkForward(node.children[i], hasStart, startKey, hasStop, stopKey, limit, res)
      if limit > 0 and res.len >= limit:
        return
    if hasStop and not keyLess[K](node.keys[i], stopKey):
      return
    if not hasStart or not keyLess[K](node.keys[i], startKey):
      res.add((readStoredKey[K](node.keys[i]), node.vals[i]))
      if limit > 0 and res.len >= limit:
        return
  if not node.leaf:
    walkForward(node.children[nk], hasStart, startKey, hasStop, stopKey, limit, res)

proc walkReverse[K, V](
    node: BTreeNode[K, V],
    hasStart: bool,
    startKey: K,
    hasStop: bool,
    stopKey: K,
    limit: int,
    res: var seq[(K, V)],
) {.gcsafe.} =
  if node.isNil:
    return
  if limit > 0 and res.len >= limit:
    return
  let nk = int(node.nKeys)
  let rightChildIdx = if hasStop: lowerBound(node, stopKey) else: nk
  if not node.leaf and rightChildIdx <= nk:
    walkReverse(node.children[rightChildIdx], hasStart, startKey, hasStop, stopKey, limit, res)
    if limit > 0 and res.len >= limit:
      return
  var i = rightChildIdx - 1
  while i >= 0:
    if hasStart and keyLess[K](node.keys[i], startKey):
      return
    if not hasStop or keyLess[K](node.keys[i], stopKey):
      res.add((readStoredKey[K](node.keys[i]), node.vals[i]))
      if limit > 0 and res.len >= limit:
        return
    if not node.leaf:
      walkReverse(node.children[i], hasStart, startKey, hasStop, stopKey, limit, res)
      if limit > 0 and res.len >= limit:
        return
    dec i

proc scanRange*[K, V](
    t: BTree[K, V],
    hasStart = false,
    startKey: K = default(K),
    hasStop = false,
    stopKey: K = default(K),
    reverse = false,
    limit = 0,
): seq[(K, V)] {.gcsafe.} =
  ## Returns entries in half-open range `[startKey, stopKey)` in ascending
  ## (`reverse = false`) or descending (`reverse = true`) order.
  if t.root.isNil or limit < 0:
    return
  if hasStart and hasStop and not (startKey < stopKey):
    return
  if reverse:
    walkReverse(t.root, hasStart, startKey, hasStop, stopKey, limit, result)
  else:
    walkForward(t.root, hasStart, startKey, hasStop, stopKey, limit, result)

proc scanBetween*[K, V](
    t: BTree[K, V],
    startKey, stopKey: K,
    reverse = false,
    limit = 0,
): seq[(K, V)] {.gcsafe.} =
  ## Returns entries in bounded half-open range `[startKey, stopKey)` with both
  ## bounds active.
  t.scanRange(
    hasStart = true,
    startKey = startKey,
    hasStop = true,
    stopKey = stopKey,
    reverse = reverse,
    limit = limit,
  )

proc countForward[K, V](
    node: BTreeNode[K, V],
    hasStart: bool,
    startKey: K,
    hasStop: bool,
    stopKey: K,
    acc: var int,
) {.gcsafe.} =
  if node.isNil:
    return
  let nk = int(node.nKeys)
  let startIdx = if hasStart: lowerBound(node, startKey) else: 0
  for i in startIdx ..< nk:
    if not node.leaf:
      countForward(node.children[i], hasStart, startKey, hasStop, stopKey, acc)
    if hasStop and not keyLess[K](node.keys[i], stopKey):
      return
    if not hasStart or not keyLess[K](node.keys[i], startKey):
      inc acc
  if not node.leaf:
    countForward(node.children[nk], hasStart, startKey, hasStop, stopKey, acc)

proc countRange*[K, V](
    t: BTree[K, V],
    hasStart = false,
    startKey: K = default(K),
    hasStop = false,
    stopKey: K = default(K),
): int {.gcsafe.} =
  ## Counts entries in half-open range `[startKey, stopKey)` in O(log N + K).
  if t.root.isNil:
    return 0
  if hasStart and hasStop and not (startKey < stopKey):
    return 0
  if not hasStart and not hasStop:
    return t.count
  countForward(t.root, hasStart, startKey, hasStop, stopKey, result)

proc visitForward[K, V](
    node: BTreeNode[K, V],
    hasStart: bool,
    startKey: K,
    hasStop: bool,
    stopKey: K,
    visitor: proc(k: K, v: V): bool {.gcsafe, raises: [].},
): bool {.gcsafe.} =
  if node.isNil:
    return true
  let nk = int(node.nKeys)
  let startIdx = if hasStart: lowerBound(node, startKey) else: 0
  for i in startIdx ..< nk:
    if not node.leaf:
      if not (hasStart and not keyGreater[K](node.keys[i], startKey)):
        if not visitForward(node.children[i], hasStart, startKey, hasStop, stopKey, visitor):
          return false
    if hasStop and not keyLess[K](node.keys[i], stopKey):
      return false
    if not hasStart or not keyLess[K](node.keys[i], startKey):
      if not visitor(readStoredKey[K](node.keys[i]), node.vals[i]):
        return false
  if not node.leaf:
    return visitForward(node.children[nk], hasStart, startKey, hasStop, stopKey, visitor)
  true

proc visitReverse[K, V](
    node: BTreeNode[K, V],
    hasStart: bool,
    startKey: K,
    hasStop: bool,
    stopKey: K,
    visitor: proc(k: K, v: V): bool {.gcsafe, raises: [].},
): bool {.gcsafe.} =
  if node.isNil:
    return true
  let nk = int(node.nKeys)
  let rightChildIdx = if hasStop: lowerBound(node, stopKey) else: nk
  if not node.leaf and rightChildIdx <= nk:
    if not visitReverse(node.children[rightChildIdx], hasStart, startKey, hasStop, stopKey, visitor):
      return false
  var i = rightChildIdx - 1
  while i >= 0:
    if hasStart and keyLess[K](node.keys[i], startKey):
      return false
    if not hasStop or keyLess[K](node.keys[i], stopKey):
      if not visitor(readStoredKey[K](node.keys[i]), node.vals[i]):
        return false
    if not node.leaf:
      if not (hasStart and not keyGreater[K](node.keys[i], startKey)):
        if not visitReverse(node.children[i], hasStart, startKey, hasStop, stopKey, visitor):
          return false
    dec i
  true

proc forEachRange*[K, V](
    t: BTree[K, V],
    visitor: proc(k: K, v: V): bool {.gcsafe, raises: [].},
    hasStart = false,
    startKey: K = default(K),
    hasStop = false,
    stopKey: K = default(K),
    reverse = false,
) {.gcsafe.} =
  ## Streams entries in half-open range `[startKey, stopKey)` in ascending or
  ## descending order with zero intermediate allocation. Return `false` to stop.
  if t.root.isNil:
    return
  if hasStart and hasStop and not (startKey < stopKey):
    return
  if reverse:
    discard visitReverse(t.root, hasStart, startKey, hasStop, stopKey, visitor)
  else:
    discard visitForward(t.root, hasStart, startKey, hasStop, stopKey, visitor)

# --- Structural cloneMapped (retained for generic transforms) ----------------

proc cloneNodeMapped[K, V, W](
    node: BTreeNode[K, V], mapVal: proc(v: V): W {.gcsafe, raises: [].}
): BTreeNode[K, W] {.gcsafe.} =
  if node.isNil:
    return nil
  let nk = int(node.nKeys)
  result = newNode[K, W](node.leaf)
  result.nKeys = node.nKeys
  for i in 0 ..< nk:
    result.keys[i] = cloneStoredKey[K](node.keys[i])
    result.vals[i] = mapVal(node.vals[i])
  if not node.leaf:
    for i in 0 .. nk:
      result.children[i] = cloneNodeMapped(node.children[i], mapVal)

proc cloneMapped*[K, V, W](
    t: BTree[K, V], mapVal: proc(v: V): W {.gcsafe, raises: [].}
): BTree[K, W] {.gcsafe.} =
  ## Structurally clones `t`, transforming each value via `mapVal`.
  BTree[K, W](root: cloneNodeMapped(t.root, mapVal), count: t.count)

# --- Memory-safe O(log N) seekable BTreeCursor -------------------------------

proc close*[K, V](c: var BTreeCursor[K, V]) {.gcsafe.} =
  ## Releases the cursor's CoW root reference and clears its stack.
  c.valid = false
  c.stack.setLen(0)
  if c.ownsRoot and not c.root.isNil:
    let r = c.root
    c.root = nil
    c.ownsRoot = false
    releaseNode(r)
  else:
    c.root = nil
    c.ownsRoot = false

proc `=destroy`*[K, V](c: BTreeCursor[K, V]) =
  if c.ownsRoot and not c.root.isNil:
    releaseNode(c.root)
  `=destroy`(c.stack)

proc `=copy`*[K, V](dest: var BTreeCursor[K, V], src: BTreeCursor[K, V]) =
  if dest.root == src.root and dest.ownsRoot == src.ownsRoot:
    dest.stack = src.stack
    dest.valid = src.valid
    return
  if src.ownsRoot and not src.root.isNil:
    retainNode(src.root)
  if dest.ownsRoot and not dest.root.isNil:
    releaseNode(dest.root)
  dest.root = src.root
  dest.stack = src.stack
  dest.valid = src.valid
  dest.ownsRoot = src.ownsRoot

proc `=dup`*[K, V](src: BTreeCursor[K, V]): BTreeCursor[K, V] =
  if src.ownsRoot and not src.root.isNil:
    retainNode(src.root)
  BTreeCursor[K, V](
    root: src.root,
    stack: src.stack,
    valid: src.valid,
    ownsRoot: src.ownsRoot,
  )

proc initCursor*[K, V](t: BTree[K, V]): BTreeCursor[K, V] {.gcsafe.} =
  ## Creates an unpositioned cursor holding an O(1) CoW snapshot of `t`.
  ## Subsequent mutations or `t.clear()` never invalidate `c`.
  retainNode(t.root)
  BTreeCursor[K, V](
    root: t.root,
    stack: newSeqOfCap[BTreePathFrame[K, V]](8),
    valid: false,
    ownsRoot: true,
  )

proc initBorrowedCursor*[K, V](root: BTreeNode[K, V]): BTreeCursor[K, V] {.gcsafe.} =
  ## Internal: creates a cursor over a root whose lifetime is managed externally
  ## (e.g., by `Volume`'s `SnapData` under `VolumeState.lock`).
  BTreeCursor[K, V](
    root: root,
    stack: newSeqOfCap[BTreePathFrame[K, V]](8),
    valid: false,
    ownsRoot: false,
  )

func key*[K, V](c: BTreeCursor[K, V]): K {.inline, gcsafe.} =
  ## Returns the key at the cursor's current position. Requires `c.valid`.
  if not c.valid or c.stack.len == 0:
    raise newException(IndexDefect, "BTreeCursor is not positioned at a valid entry")
  let top = c.stack[^1]
  readStoredKey[K](top.node.keys[top.idx])

func val*[K, V](c: BTreeCursor[K, V]): V {.inline, gcsafe.} =
  ## Returns the value at the cursor's current position. Requires `c.valid`.
  if not c.valid or c.stack.len == 0:
    raise newException(IndexDefect, "BTreeCursor is not positioned at a valid entry")
  let top = c.stack[^1]
  top.node.vals[top.idx]

proc seekFirst*[K, V](c: var BTreeCursor[K, V]): bool {.gcsafe.} =
  ## Positions `c` at the smallest key in O(log N).
  c.stack.setLen(0)
  var cur = c.root
  if cur.isNil:
    c.valid = false
    return false
  while not cur.leaf:
    c.stack.add(BTreePathFrame[K, V](node: cur, idx: 0))
    cur = cur.children[0]
  if cur.nKeys > 0'u8:
    c.stack.add(BTreePathFrame[K, V](node: cur, idx: 0))
    c.valid = true
    return true
  c.valid = false
  false

proc seekLast*[K, V](c: var BTreeCursor[K, V]): bool {.gcsafe.} =
  ## Positions `c` at the largest key in O(log N).
  c.stack.setLen(0)
  var cur = c.root
  if cur.isNil:
    c.valid = false
    return false
  while not cur.leaf:
    let lastChild = int(cur.nKeys)
    c.stack.add(BTreePathFrame[K, V](node: cur, idx: lastChild))
    cur = cur.children[lastChild]
  if cur.nKeys > 0'u8:
    c.stack.add(BTreePathFrame[K, V](node: cur, idx: int(cur.nKeys) - 1))
    c.valid = true
    return true
  c.valid = false
  false

proc seek*[K, V](c: var BTreeCursor[K, V], target: K): bool {.gcsafe.} =
  ## Positions `c` at the smallest key `>= target` in O(log N).
  c.stack.setLen(0)
  var cur = c.root
  if cur.isNil:
    c.valid = false
    return false
  while true:
    let nk = int(cur.nKeys)
    let i = lowerBound(cur, target)
    if i < nk and not keyGreater[K](cur.keys[i], target):
      c.stack.add(BTreePathFrame[K, V](node: cur, idx: i))
      c.valid = true
      return true
    if cur.leaf:
      if i < nk:
        c.stack.add(BTreePathFrame[K, V](node: cur, idx: i))
        c.valid = true
        return true
      while c.stack.len > 0:
        if c.stack[^1].idx < int(c.stack[^1].node.nKeys):
          c.valid = true
          return true
        c.stack.setLen(c.stack.len - 1)
      c.valid = false
      return false
    c.stack.add(BTreePathFrame[K, V](node: cur, idx: i))
    cur = cur.children[i]

proc seekLt*[K, V](c: var BTreeCursor[K, V], target: K): bool {.gcsafe.} =
  ## Positions `c` at the largest key `< target` in O(log N).
  c.stack.setLen(0)
  var cur = c.root
  if cur.isNil:
    c.valid = false
    return false
  while true:
    let i = lowerBound(cur, target)
    if cur.leaf:
      if i > 0:
        c.stack.add(BTreePathFrame[K, V](node: cur, idx: i - 1))
        c.valid = true
        return true
      while c.stack.len > 0:
        if c.stack[^1].idx > 0:
          dec c.stack[^1].idx
          c.valid = true
          return true
        c.stack.setLen(c.stack.len - 1)
      c.valid = false
      return false
    c.stack.add(BTreePathFrame[K, V](node: cur, idx: i))
    cur = cur.children[i]

proc next*[K, V](c: var BTreeCursor[K, V]): bool {.gcsafe.} =
  ## Advances `c` to the next greater key in O(1) amortized time.
  if not c.valid or c.stack.len == 0:
    c.valid = false
    return false
  let cur = c.stack[^1].node
  let idx = c.stack[^1].idx
  if not cur.leaf:
    c.stack[^1].idx = idx + 1
    var child = cur.children[idx + 1]
    while not child.leaf:
      c.stack.add(BTreePathFrame[K, V](node: child, idx: 0))
      child = child.children[0]
    c.stack.add(BTreePathFrame[K, V](node: child, idx: 0))
    return true
  if idx + 1 < int(cur.nKeys):
    c.stack[^1].idx = idx + 1
    return true
  c.stack.setLen(c.stack.len - 1)
  while c.stack.len > 0:
    if c.stack[^1].idx < int(c.stack[^1].node.nKeys):
      return true
    c.stack.setLen(c.stack.len - 1)
  c.valid = false
  false

proc prev*[K, V](c: var BTreeCursor[K, V]): bool {.gcsafe.} =
  ## Moves `c` to the next smaller key in O(1) amortized time.
  if not c.valid or c.stack.len == 0:
    c.valid = false
    return false
  let cur = c.stack[^1].node
  let idx = c.stack[^1].idx
  if not cur.leaf:
    var child = cur.children[idx]
    while not child.leaf:
      let lastChild = int(child.nKeys)
      c.stack.add(BTreePathFrame[K, V](node: child, idx: lastChild))
      child = child.children[lastChild]
    c.stack.add(BTreePathFrame[K, V](node: child, idx: int(child.nKeys) - 1))
    return true
  if idx > 0:
    c.stack[^1].idx = idx - 1
    return true
  c.stack.setLen(c.stack.len - 1)
  while c.stack.len > 0:
    if c.stack[^1].idx > 0:
      dec c.stack[^1].idx
      return true
    c.stack.setLen(c.stack.len - 1)
  c.valid = false
  false

# --- O(log N)-space snapshot iterators ---------------------------------------

iterator pairs*[K, V](t: BTree[K, V]): (K, V) =
  ## Iterates all `(key, val)` pairs in ascending key order using O(log N) space
  ## over an O(1) CoW snapshot of `t`.
  var cur = initCursor(t)
  if cur.seekFirst():
    while cur.valid:
      yield (cur.key(), cur.val())
      discard cur.next()

iterator keys*[K, V](t: BTree[K, V]): K =
  ## Iterates all keys in ascending order using O(log N) space.
  var cur = initCursor(t)
  if cur.seekFirst():
    while cur.valid:
      yield cur.key()
      discard cur.next()

iterator values*[K, V](t: BTree[K, V]): V =
  ## Iterates all values in ascending key order using O(log N) space.
  var cur = initCursor(t)
  if cur.seekFirst():
    while cur.valid:
      yield cur.val()
      discard cur.next()
