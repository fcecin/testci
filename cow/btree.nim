## Pure-Nim cache-friendly generic B-tree (`cow/btree.nim`).
##
## Zero external dependencies, O(log N) lookup/insert/delete, O(log N + K)
## ascending and descending half-open range scans `[start, stop)` and prefix
## scans. Used both inside `cow/volume` for ordered byte-key queries and
## directly by `logkv`-style Prevayler in-RAM indexes.

{.push raises: [].}

const
  BTreeOrder* = 16
    ## Minimum degree `t`: each non-root node holds `[t - 1, 2*t - 1]` keys
    ## (`15 .. 31` keys) and up to `32` children, fitting in a few cache lines.
  BTreeMaxKeys = 2 * BTreeOrder - 1
  BTreeMinKeys = BTreeOrder - 1

type
  BTreeNodeObj[K, V] = object
    leaf: bool
    keys: seq[K]
    vals: seq[V]
    children: seq[ptr BTreeNodeObj[K, V]]

  BTreeNode[K, V] = ptr BTreeNodeObj[K, V]

  BTree*[K, V] = object
    ## Ordered map backed by an in-memory B-tree (`<` defines key order).
    ## Nodes live on the shared allocator (`createShared`/`deallocShared`) with
    ## zero cyclic ORC references, making `BTree` 100% safe across OS threads.
    root: BTreeNode[K, V]
    count: int

  BTreePathFrame[K, V] = object
    node: BTreeNode[K, V]
    idx: int

  BTreeCursor*[K, V] = object
    ## Zero-allocation O(log N) seekable, bidirectional cursor over an
    ## immutable or read-locked `BTree`.
    root: BTreeNode[K, V]
    stack: seq[BTreePathFrame[K, V]]
    valid*: bool

proc newNode[K, V](leaf: bool): BTreeNode[K, V] =
  result = createShared(BTreeNodeObj[K, V])
  result.leaf = leaf
  result.keys = newSeqOfCap[K](BTreeMaxKeys)
  result.vals = newSeqOfCap[V](BTreeMaxKeys)
  if not leaf:
    result.children = newSeqOfCap[BTreeNode[K, V]](BTreeMaxKeys + 1)

proc freeSingleNode[K, V](n: BTreeNode[K, V]) {.gcsafe.} =
  if not n.isNil:
    {.cast(gcsafe).}:
      `=destroy`(n[])
    deallocShared(n)

proc freeTree[K, V](n: BTreeNode[K, V]) {.gcsafe.} =
  if n.isNil:
    return
  if not n.leaf:
    for ch in n.children:
      freeTree(ch)
  {.cast(gcsafe).}:
    `=destroy`(n[])
  deallocShared(n)

proc cloneNode[K, V](n: BTreeNode[K, V]): BTreeNode[K, V] =
  if n.isNil:
    return nil
  result = createShared(BTreeNodeObj[K, V])
  result.leaf = n.leaf
  result.keys = n.keys
  result.vals = n.vals
  if not n.leaf:
    result.children = newSeqOfCap[BTreeNode[K, V]](n.children.len)
    for ch in n.children:
      result.children.add(cloneNode(ch))

proc `=destroy`*[K, V](t: BTree[K, V]) =
  freeTree(t.root)

proc `=sink`*[K, V](dest: var BTree[K, V], src: BTree[K, V]) =
  freeTree(dest.root)
  dest.root = src.root
  dest.count = src.count

proc `=copy`*[K, V](dest: var BTree[K, V], src: BTree[K, V]) =
  if dest.root == src.root:
    return
  freeTree(dest.root)
  dest.root = cloneNode(src.root)
  dest.count = src.count

proc `=dup`*[K, V](src: BTree[K, V]): BTree[K, V] =
  BTree[K, V](root: cloneNode(src.root), count: src.count)

proc initBTree*[K, V](): BTree[K, V] =
  BTree[K, V](root: nil, count: 0)

func len*[K, V](t: BTree[K, V]): int {.inline.} =
  t.count

proc clear*[K, V](t: var BTree[K, V]) =
  freeTree(t.root)
  t.root = nil
  t.count = 0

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

func lowerBound[K](keys: seq[K], key: K): int {.inline.} =
  ## First index `i` in `0 .. keys.len` with `not (keys[i] < key)`.
  var lo = 0
  var hi = keys.len
  while lo < hi:
    let mid = lo + ((hi - lo) shr 1)
    if keys[mid] < key:
      lo = mid + 1
    else:
      hi = mid
  lo

proc tryGet*[K, V](t: BTree[K, V], key: K, val: var V): bool =
  var cur = t.root
  while not cur.isNil:
    let i = lowerBound(cur.keys, key)
    if i < cur.keys.len and not (key < cur.keys[i]):
      val = cur.vals[i]
      return true
    if cur.leaf:
      return false
    cur = cur.children[i]
  false

proc contains*[K, V](t: BTree[K, V], key: K): bool =
  var cur = t.root
  while not cur.isNil:
    let i = lowerBound(cur.keys, key)
    if i < cur.keys.len and not (key < cur.keys[i]):
      return true
    if cur.leaf:
      return false
    cur = cur.children[i]
  false

proc getOrDefault*[K, V](t: BTree[K, V], key: K): V =
  var v: V
  if t.tryGet(key, v):
    return v
  default(V)

proc splitChild[K, V](parent: BTreeNode[K, V], idx: int) =
  let full = parent.children[idx]
  let right = newNode[K, V](full.leaf)
  let mid = BTreeOrder - 1

  let midKey = full.keys[mid]
  let midVal = full.vals[mid]

  for j in (mid + 1) ..< full.keys.len:
    right.keys.add(full.keys[j])
    right.vals.add(full.vals[j])
  full.keys.setLen(mid)
  full.vals.setLen(mid)

  if not full.leaf:
    for j in (mid + 1) ..< full.children.len:
      right.children.add(full.children[j])
    full.children.setLen(mid + 1)

  parent.keys.insert(midKey, idx)
  parent.vals.insert(midVal, idx)
  parent.children.insert(right, idx + 1)

proc insertNonFull[K, V](node: BTreeNode[K, V], key: K, val: V): bool =
  ## Inserts or updates `(key, val)`. Returns `true` if `key` already existed.
  var cur = node
  while true:
    let i = lowerBound(cur.keys, key)
    if i < cur.keys.len and not (key < cur.keys[i]):
      cur.vals[i] = val
      return true
    if cur.leaf:
      cur.keys.insert(key, i)
      cur.vals.insert(val, i)
      return false
    var childIdx = i
    if cur.children[childIdx].keys.len == BTreeMaxKeys:
      splitChild(cur, childIdx)
      if not (key < cur.keys[childIdx]):
        if not (cur.keys[childIdx] < key):
          cur.vals[childIdx] = val
          return true
        inc childIdx
    cur = cur.children[childIdx]

proc put*[K, V](t: var BTree[K, V], key: K, val: V): bool =
  ## Inserts or overwrites `key -> val`. Returns `true` if `key` was replaced.
  if t.root.isNil:
    let r = newNode[K, V](leaf = true)
    r.keys.add(key)
    r.vals.add(val)
    t.root = r
    t.count = 1
    return false
  if t.root.keys.len == BTreeMaxKeys:
    let newRoot = newNode[K, V](leaf = false)
    newRoot.children.add(t.root)
    splitChild(newRoot, 0)
    t.root = newRoot
  let replaced = insertNonFull(t.root, key, val)
  if not replaced:
    inc t.count
  replaced

proc `[]=`*[K, V](t: var BTree[K, V], key: K, val: V) {.inline.} =
  discard t.put(key, val)

# --- Deletion (standard CLRS top-down borrow/merge) --------------------------

proc mergeChildren[K, V](node: BTreeNode[K, V], idx: int) =
  let left = node.children[idx]
  let right = node.children[idx + 1]

  left.keys.add(node.keys[idx])
  left.vals.add(node.vals[idx])
  for j in 0 ..< right.keys.len:
    left.keys.add(right.keys[j])
    left.vals.add(right.vals[j])
  if not left.leaf:
    for j in 0 ..< right.children.len:
      left.children.add(right.children[j])

  node.keys.delete(idx)
  node.vals.delete(idx)
  node.children.delete(idx + 1)
  freeSingleNode(right)

proc borrowFromPrev[K, V](node: BTreeNode[K, V], idx: int) =
  let child = node.children[idx]
  let sibling = node.children[idx - 1]

  child.keys.insert(node.keys[idx - 1], 0)
  child.vals.insert(node.vals[idx - 1], 0)
  if not child.leaf:
    child.children.insert(sibling.children[^1], 0)
    sibling.children.setLen(sibling.children.len - 1)

  node.keys[idx - 1] = sibling.keys[^1]
  node.vals[idx - 1] = sibling.vals[^1]
  sibling.keys.setLen(sibling.keys.len - 1)
  sibling.vals.setLen(sibling.vals.len - 1)

proc borrowFromNext[K, V](node: BTreeNode[K, V], idx: int) =
  let child = node.children[idx]
  let sibling = node.children[idx + 1]

  child.keys.add(node.keys[idx])
  child.vals.add(node.vals[idx])
  if not child.leaf:
    child.children.add(sibling.children[0])
    sibling.children.delete(0)

  node.keys[idx] = sibling.keys[0]
  node.vals[idx] = sibling.vals[0]
  sibling.keys.delete(0)
  sibling.vals.delete(0)

proc fillChild[K, V](node: BTreeNode[K, V], idx: int) =
  if idx > 0 and node.children[idx - 1].keys.len >= BTreeOrder:
    borrowFromPrev(node, idx)
  elif idx + 1 < node.children.len and node.children[idx + 1].keys.len >= BTreeOrder:
    borrowFromNext(node, idx)
  else:
    if idx + 1 < node.children.len:
      mergeChildren(node, idx)
    else:
      mergeChildren(node, idx - 1)

proc getPred[K, V](node: BTreeNode[K, V], idx: int): (K, V) =
  var cur = node.children[idx]
  while not cur.leaf:
    cur = cur.children[^1]
  (cur.keys[^1], cur.vals[^1])

proc getSucc[K, V](node: BTreeNode[K, V], idx: int): (K, V) =
  var cur = node.children[idx + 1]
  while not cur.leaf:
    cur = cur.children[0]
  (cur.keys[0], cur.vals[0])

proc deleteFromNode[K, V](
    node: BTreeNode[K, V], key: K, removedVal: var V
): bool =
  let idx = lowerBound(node.keys, key)
  if idx < node.keys.len and not (key < node.keys[idx]):
    removedVal = node.vals[idx]
    if node.leaf:
      node.keys.delete(idx)
      node.vals.delete(idx)
      return true
    if node.children[idx].keys.len >= BTreeOrder:
      let (pk, pv) = getPred(node, idx)
      node.keys[idx] = pk
      node.vals[idx] = pv
      var dummy: V
      discard deleteFromNode(node.children[idx], pk, dummy)
      return true
    elif node.children[idx + 1].keys.len >= BTreeOrder:
      let (sk, sv) = getSucc(node, idx)
      node.keys[idx] = sk
      node.vals[idx] = sv
      var dummy: V
      discard deleteFromNode(node.children[idx + 1], sk, dummy)
      return true
    else:
      mergeChildren(node, idx)
      var dummy: V
      discard deleteFromNode(node.children[idx], key, dummy)
      return true

  if node.leaf:
    return false

  let isLast = (idx == node.keys.len)
  if node.children[idx].keys.len < BTreeOrder:
    fillChild(node, idx)
  if isLast and idx > node.keys.len:
    return deleteFromNode(node.children[idx - 1], key, removedVal)
  return deleteFromNode(node.children[idx], key, removedVal)

proc del*[K, V](t: var BTree[K, V], key: K, removedVal: var V): bool =
  ## Deletes `key` if present, storing its old value in `removedVal`.
  if t.root.isNil:
    return false
  let found = deleteFromNode(t.root, key, removedVal)
  if found:
    dec t.count
    if t.root.keys.len == 0:
      let oldRoot = t.root
      if oldRoot.leaf:
        t.root = nil
      else:
        t.root = oldRoot.children[0]
      freeSingleNode(oldRoot)
  found

proc del*[K, V](t: var BTree[K, V], key: K): bool =
  var dummy: V
  t.del(key, dummy)

# --- Min / Max & Ordered Range Scans -----------------------------------------

proc minEntry*[K, V](t: BTree[K, V], key: var K, val: var V): bool =
  if t.root.isNil:
    return false
  var cur = t.root
  while not cur.leaf:
    cur = cur.children[0]
  key = cur.keys[0]
  val = cur.vals[0]
  true

proc maxEntry*[K, V](t: BTree[K, V], key: var K, val: var V): bool =
  if t.root.isNil:
    return false
  var cur = t.root
  while not cur.leaf:
    cur = cur.children[^1]
  key = cur.keys[^1]
  val = cur.vals[^1]
  true

proc walkForward[K, V](
    node: BTreeNode[K, V],
    hasStart: bool,
    startKey: K,
    hasStop: bool,
    stopKey: K,
    limit: int,
    res: var seq[(K, V)],
) =
  if node.isNil:
    return
  if limit > 0 and res.len >= limit:
    return
  let startIdx = if hasStart: lowerBound(node.keys, startKey) else: 0
  for i in startIdx ..< node.keys.len:
    if not node.leaf:
      walkForward(node.children[i], hasStart, startKey, hasStop, stopKey, limit, res)
      if limit > 0 and res.len >= limit:
        return
    if hasStop and not (node.keys[i] < stopKey):
      return
    if not hasStart or not (node.keys[i] < startKey):
      res.add((node.keys[i], node.vals[i]))
      if limit > 0 and res.len >= limit:
        return
  if not node.leaf:
    walkForward(node.children[node.keys.len], hasStart, startKey, hasStop, stopKey, limit, res)

proc walkReverse[K, V](
    node: BTreeNode[K, V],
    hasStart: bool,
    startKey: K,
    hasStop: bool,
    stopKey: K,
    limit: int,
    res: var seq[(K, V)],
) =
  if node.isNil:
    return
  if limit > 0 and res.len >= limit:
    return
  # Find rightmost key index `< stopKey` (if hasStop) or `node.keys.len - 1`.
  let rightChildIdx =
    if hasStop:
      lowerBound(node.keys, stopKey)
    else:
      node.keys.len
  if not node.leaf and rightChildIdx < node.children.len:
    walkReverse(node.children[rightChildIdx], hasStart, startKey, hasStop, stopKey, limit, res)
    if limit > 0 and res.len >= limit:
      return
  var i = rightChildIdx - 1
  while i >= 0:
    if hasStart and node.keys[i] < startKey:
      return
    if not hasStop or node.keys[i] < stopKey:
      res.add((node.keys[i], node.vals[i]))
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
): seq[(K, V)] =
  ## Returns entries in half-open range `[startKey, stopKey)` in ascending
  ## (`reverse = false`) or descending (`reverse = true`) order.
  if t.root.isNil:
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
): seq[(K, V)] =
  ## Returns entries in bounded half-open range `[startKey, stopKey)` with both
  ## bounds active (convenience wrapper over `scanRange`).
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
) =
  if node.isNil:
    return
  let startIdx = if hasStart: lowerBound(node.keys, startKey) else: 0
  for i in startIdx ..< node.keys.len:
    if not node.leaf:
      countForward(node.children[i], hasStart, startKey, hasStop, stopKey, acc)
    if hasStop and not (node.keys[i] < stopKey):
      return
    if not hasStart or not (node.keys[i] < startKey):
      inc acc
  if not node.leaf:
    countForward(node.children[node.keys.len], hasStart, startKey, hasStop, stopKey, acc)

proc countRange*[K, V](
    t: BTree[K, V],
    hasStart = false,
    startKey: K = default(K),
    hasStop = false,
    stopKey: K = default(K),
): int =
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
): bool =
  ## Returns `false` to stop early.
  if node.isNil:
    return true
  let startIdx = if hasStart: lowerBound(node.keys, startKey) else: 0
  for i in startIdx ..< node.keys.len:
    if not node.leaf:
      if not (hasStart and not (startKey < node.keys[i])):
        if not visitForward(node.children[i], hasStart, startKey, hasStop, stopKey, visitor):
          return false
    if hasStop and not (node.keys[i] < stopKey):
      return false
    if not hasStart or not (node.keys[i] < startKey):
      if not visitor(node.keys[i], node.vals[i]):
        return false
  if not node.leaf:
    return visitForward(node.children[node.keys.len], hasStart, startKey, hasStop, stopKey, visitor)
  true

proc visitReverse[K, V](
    node: BTreeNode[K, V],
    hasStart: bool,
    startKey: K,
    hasStop: bool,
    stopKey: K,
    visitor: proc(k: K, v: V): bool {.gcsafe, raises: [].},
): bool =
  ## Returns `false` to stop early.
  if node.isNil:
    return true
  let rightChildIdx =
    if hasStop:
      lowerBound(node.keys, stopKey)
    else:
      node.keys.len
  if not node.leaf and rightChildIdx < node.children.len:
    if not visitReverse(node.children[rightChildIdx], hasStart, startKey, hasStop, stopKey, visitor):
      return false
  var i = rightChildIdx - 1
  while i >= 0:
    if hasStart and node.keys[i] < startKey:
      return false
    if not hasStop or node.keys[i] < stopKey:
      if not visitor(node.keys[i], node.vals[i]):
        return false
    if not node.leaf:
      if not (hasStart and not (startKey < node.keys[i])):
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
) =
  ## Streams entries in half-open range `[startKey, stopKey)` in ascending or
  ## descending order with zero intermediate allocation. Return `false` from
  ## `visitor` to stop early.
  if t.root.isNil:
    return
  if hasStart and hasStop and not (startKey < stopKey):
    return
  if reverse:
    discard visitReverse(t.root, hasStart, startKey, hasStop, stopKey, visitor)
  else:
    discard visitForward(t.root, hasStart, startKey, hasStop, stopKey, visitor)

proc collectAll[K, V](node: BTreeNode[K, V], res: var seq[(K, V)]) =
  if node.isNil:
    return
  for i in 0 ..< node.keys.len:
    if not node.leaf:
      collectAll(node.children[i], res)
    res.add((node.keys[i], node.vals[i]))
  if not node.leaf:
    collectAll(node.children[node.keys.len], res)

iterator pairs*[K, V](t: BTree[K, V]): (K, V) =
  var all = newSeqOfCap[(K, V)](t.count)
  collectAll(t.root, all)
  for item in all:
    yield item

iterator keys*[K, V](t: BTree[K, V]): K =
  var all = newSeqOfCap[(K, V)](t.count)
  collectAll(t.root, all)
  for item in all:
    yield item[0]

iterator values*[K, V](t: BTree[K, V]): V =
  var all = newSeqOfCap[(K, V)](t.count)
  collectAll(t.root, all)
  for item in all:
    yield item[1]

# --- Structural O(N) clone & O(log N) seekable BTreeCursor -------------------

proc cloneNodeMapped[K, V, W](
    node: BTreeNode[K, V], mapVal: proc(v: V): W {.gcsafe, raises: [].}
): BTreeNode[K, W] =
  if node.isNil:
    return nil
  result = createShared(BTreeNodeObj[K, W])
  result.leaf = node.leaf
  result.keys = node.keys
  result.vals = newSeqOfCap[W](node.vals.len)
  for v in node.vals:
    result.vals.add(mapVal(v))
  if not node.leaf:
    result.children = newSeqOfCap[BTreeNode[K, W]](node.children.len)
    for ch in node.children:
      result.children.add(cloneNodeMapped(ch, mapVal))

proc cloneMapped*[K, V, W](
    t: BTree[K, V], mapVal: proc(v: V): W {.gcsafe, raises: [].}
): BTree[K, W] =
  ## Structurally clones `t` in O(N) without rebalancing, transforming each
  ## value via `mapVal`. Ideal for MVCC snapshots.
  BTree[K, W](root: cloneNodeMapped(t.root, mapVal), count: t.count)

func nodePtr[K, V](n: BTreeNode[K, V]): BTreeNode[K, V] {.inline.} =
  n

proc initCursor*[K, V](t: BTree[K, V]): BTreeCursor[K, V] =
  ## Creates an unpositioned cursor over `t`. Call `seekFirst`, `seekLast`,
  ## `seek`, or `seekLt` before reading `key` / `val`.
  BTreeCursor[K, V](
    root: nodePtr(t.root),
    stack: newSeqOfCap[BTreePathFrame[K, V]](8),
    valid: false,
  )

func key*[K, V](c: BTreeCursor[K, V]): K {.inline.} =
  let top = c.stack[^1]
  top.node.keys[top.idx]

func val*[K, V](c: BTreeCursor[K, V]): V {.inline.} =
  let top = c.stack[^1]
  top.node.vals[top.idx]

proc seekFirst*[K, V](c: var BTreeCursor[K, V]): bool =
  ## Positions `c` at the smallest key in the tree in O(log N).
  c.stack.setLen(0)
  var cur = c.root
  if cur.isNil:
    c.valid = false
    return false
  while not cur.leaf:
    c.stack.add(BTreePathFrame[K, V](node: cur, idx: 0))
    cur = nodePtr(cur.children[0])
  if cur.keys.len > 0:
    c.stack.add(BTreePathFrame[K, V](node: cur, idx: 0))
    c.valid = true
    return true
  c.valid = false
  false

proc seekLast*[K, V](c: var BTreeCursor[K, V]): bool =
  ## Positions `c` at the largest key in the tree in O(log N).
  c.stack.setLen(0)
  var cur = c.root
  if cur.isNil:
    c.valid = false
    return false
  while not cur.leaf:
    let lastChild = cur.keys.len
    c.stack.add(BTreePathFrame[K, V](node: cur, idx: lastChild))
    cur = nodePtr(cur.children[lastChild])
  if cur.keys.len > 0:
    c.stack.add(BTreePathFrame[K, V](node: cur, idx: cur.keys.len - 1))
    c.valid = true
    return true
  c.valid = false
  false

proc seek*[K, V](c: var BTreeCursor[K, V], target: K): bool =
  ## Positions `c` at the smallest key `>= target` in O(log N).
  c.stack.setLen(0)
  var cur = c.root
  if cur.isNil:
    c.valid = false
    return false
  while true:
    let i = lowerBound(cur.keys, target)
    if i < cur.keys.len and not (target < cur.keys[i]):
      c.stack.add(BTreePathFrame[K, V](node: cur, idx: i))
      c.valid = true
      return true
    if cur.leaf:
      if i < cur.keys.len:
        c.stack.add(BTreePathFrame[K, V](node: cur, idx: i))
        c.valid = true
        return true
      while c.stack.len > 0:
        if c.stack[^1].idx < c.stack[^1].node.keys.len:
          c.valid = true
          return true
        c.stack.setLen(c.stack.len - 1)
      c.valid = false
      return false
    c.stack.add(BTreePathFrame[K, V](node: cur, idx: i))
    cur = nodePtr(cur.children[i])

proc seekLt*[K, V](c: var BTreeCursor[K, V], target: K): bool =
  ## Positions `c` at the largest key `< target` in O(log N).
  c.stack.setLen(0)
  var cur = c.root
  if cur.isNil:
    c.valid = false
    return false
  while true:
    let i = lowerBound(cur.keys, target)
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
    cur = nodePtr(cur.children[i])

proc next*[K, V](c: var BTreeCursor[K, V]): bool =
  ## Advances `c` to the next greater key in O(1) amortized time.
  if not c.valid or c.stack.len == 0:
    c.valid = false
    return false
  let cur = c.stack[^1].node
  let idx = c.stack[^1].idx
  if not cur.leaf:
    c.stack[^1].idx = idx + 1
    var child = nodePtr(cur.children[idx + 1])
    while not child.leaf:
      c.stack.add(BTreePathFrame[K, V](node: child, idx: 0))
      child = nodePtr(child.children[0])
    c.stack.add(BTreePathFrame[K, V](node: child, idx: 0))
    return true
  if idx + 1 < cur.keys.len:
    c.stack[^1].idx = idx + 1
    return true
  c.stack.setLen(c.stack.len - 1)
  while c.stack.len > 0:
    if c.stack[^1].idx < c.stack[^1].node.keys.len:
      return true
    c.stack.setLen(c.stack.len - 1)
  c.valid = false
  false

proc prev*[K, V](c: var BTreeCursor[K, V]): bool =
  ## Moves `c` to the next smaller key in O(1) amortized time.
  if not c.valid or c.stack.len == 0:
    c.valid = false
    return false
  let cur = c.stack[^1].node
  let idx = c.stack[^1].idx
  if not cur.leaf:
    var child = nodePtr(cur.children[idx])
    while not child.leaf:
      let lastChild = child.keys.len
      c.stack.add(BTreePathFrame[K, V](node: child, idx: lastChild))
      child = nodePtr(child.children[lastChild])
    c.stack.add(BTreePathFrame[K, V](node: child, idx: child.keys.len - 1))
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
