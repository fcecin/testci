## `nim-cow` — Single-level Copy-on-Write persistent shared memory for Nim.
##
## ```
##        ^__^
##        (oo)\_______
##        (__)\       )\/\
##            ||----w |
##            ||     ||
## ```
##
## Zero-copy 24-byte generational binary handles (`BlockRef`, `SnapId`),
## true O(1) persistent Copy-on-Write MVCC snapshots, O(1) `reflink` clones,
## CoW in-place-or-clone `patch`, checked raw-FD CRC32 WAL + deduplicated
## snapshot persistence, sequence-verified replication, cross-thread unlocked
## reads backed by libc shared memory (zero thread-local GC heap ownership),
## zero-SQL secondary-index `Collection` + ZigZag intersection, and cold
## `SegmentStore` + `ZoneMap` Bloom pruning.

import ./cow/[crc32, types, btree, keyenc, codec, volume, index, segments, zonemap, hooks, sugar]

export crc32, types, keyenc, codec, index, zonemap, hooks, sugar
export segments except segmentDataSnapshot, segmentNeedsSync
export volume except getOrCreateNsLock
export btree except BTreeOrder, BTreeNodeObj, BTreeNode, BTreeValHook,
  retainNode, releaseNode, releaseNodeCow, clearCow, putCow, delCow,
  ensurePathUniqueCow, initBorrowedCursor, tryGetCow
