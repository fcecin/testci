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
## Zero-copy generational binary handles (`BlockRef`, `SnapId`), MVCC snapshots,
## O(1) `reflink` clones, CoW in-place-or-clone `patch`, `logkv`-style CRC32
## WAL + directory persistence, replication streaming, cross-thread unlocked
## reads, and deterministic crash/bit-rot/ENOSPC simulation.

import ./cow/[crc32, types, btree, keyenc, codec, wal, volume, index, segments, zonemap]

export crc32, types, btree, keyenc, codec, wal, volume, index, segments, zonemap
