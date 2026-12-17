## `nim-cow` — Embedded Copy-on-Write persistent memory and cold segment archives for Nim.
##
## ```
##        ^__^
##        (oo)\_______
##        (__)\       )\/\
##            ||----w |
##            ||     ||
## ```
##
## Combines an off-GC Copy-on-Write in-memory key-value `Volume` (24-byte
## generational `BlockRef` handles, O(1) MVCC snapshots, O(1) `reflink` clones,
## serializable OCC `VolumeTx` transactions, checked raw-FD CRC32 WAL,
## streaming non-blocking CoW `save()`, secondary-indexed `Collection[T]` with
## self-describing `cow/codec`) with an append-only `SegmentStore` + `ZoneMap`
## cold archive layer using unlocked concurrent `pread()`.

import ./cow/[crc32, types, btree, keyenc, codec, volume, index, segments, zonemap, hooks, sugar]

export crc32, keyenc, codec, zonemap, hooks, sugar
export types except cowErrResult
export index except readPrimaryCursorEntry
export segments except segmentDataSnapshot, segmentDataInfo, segmentNeedsSync,
  enterExternalHookScope, leaveExternalHookScope, mixSegmentFingerprint,
  SegDataMagic, SegRecMagic, SegIdxMagic, SegMetaMagic,
  SegFormatVersion, SegHeaderSize, SegTaggedHeaderSize
export volume except getOrCreateNsLock, enterExternalHookScope, leaveExternalHookScope
export btree except BTreeOrder, BTreeNodeObj, BTreeNode, BTreeValHook, rootNode,
  retainNode, releaseNode, releaseNodeCow, clearCow, putCow, delCow,
  ensurePathUniqueCow, initBorrowedCursor, tryGetCow,
  scanRangeNode, keysNode, countRangeNode
