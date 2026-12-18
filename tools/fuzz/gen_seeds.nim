## Generates real valid seed corpora for the 5 LLVM libFuzzer parser targets so
## coverage-guided mutation starts past outer headers and CRC32 checks on tick 1.

import std/[os, tables]
import cow

type
  Holey = enum
    hA = 1
    hB = 5
    hC = 42
  Color = enum
    cRed, cGreen, cBlue
  Inner = object
    name: string
    vals: seq[int32]
    flag: bool
  KitchenSink = object
    i8: int8
    i64: int64
    u8: uint8
    u64: uint64
    f32: float32
    f64: float64
    b: bool
    ch: char
    s: string
    raw: seq[byte]
    arr: array[4, uint16]
    cs: set[Color]
    he: Holey
    rg: range[10..200]
    rf: range[-1.5..1.5]
    optS: Opt[string]
    optI: Opt[Inner]
    tab: Table[string, seq[int32]]
    otab: OrderedTable[int64, string]
    tup: (string, uint32, bool)

proc saveSeed(dir, name: string, data: openArray[byte]) =
  createDir(dir)
  var s = newString(data.len)
  if data.len > 0:
    copyMem(addr s[0], unsafeAddr data[0], data.len)
  writeFile(dir / name, s)

proc main() =
  let base =
    if paramCount() >= 1: paramStr(1)
    else: getEnv("COW_FUZZ_WORKDIR", getTempDir() / "nimcow_fuzz")

  # 1. Seeds for fuzz_wal_snap_repl (WAL, snapshot, replication, disk openVolume)
  block:
    let d = base / "work_wal" / "seed_vol"
    if dirExists(d): removeDir(d)
    createDir(d)
    let v = openVolume(d, deleteData = true).get()
    discard v.put("alpha", "hello world").get()
    discard v.put("beta", "0123456789abcdef").get()
    discard v.clone("beta", "gamma").get()
    discard v.patch("gamma", 4, "XXXX").get()
    discard v.flush(sync = true).get()
    discard v.del("alpha").get()
    discard v.delRange("b", "c").get()
    discard v.put("delta", "last").get()
    discard v.flush(sync = true).get()
    let frames = v.exportFrames().get()
    saveSeed(base / "c_wal", "s0_raw_wal", @[0'u8] & frames)
    saveSeed(base / "c_wal", "s2_crc_wal", @[2'u8] & frames)
    discard v.save().get()
    let snap = v.exportSnapshot().get()
    saveSeed(base / "c_wal", "s0_raw_snap", @[0'u8] & snap)
    saveSeed(base / "c_wal", "s1_crc_snap", @[1'u8] & snap)
    saveSeed(
      base / "c_wal",
      "s3_disk",
      @[3'u8, byte(snap.len and 0xFF), byte((snap.len shr 8) and 0xFF)] & snap & frames,
    )
    v.close()
    removeDir(d)

  # 2. Seeds for fuzz_segments (.dat, .idx, .meta)
  block:
    let d = base / "work_seg" / "seed_seg"
    if dirExists(d): removeDir(d)
    createDir(d)
    let s = openSegmentStore(d, deleteData = true).get()
    discard s.append(1'u64, cowBytes("first-record-payload"), sync = true).get()
    discard s.append(1'u64, cowBytes("second-record"), sync = true).get()
    s.sealIndex(1'u64, cowBytes("my-sealed-index-bytes"), sync = true).get()
    s.writeMeta("m", cowBytes("meta-payload"), sync = true).get()
    s.close()
    let dat = cowBytes(readFile(d / "seg_0000000000000001.dat"))
    let idx = cowBytes(readFile(d / "seg_0000000000000001.idx"))
    saveSeed(base / "c_seg", "s0_dat", @[0'u8] & dat)
    saveSeed(base / "c_seg", "s1_dat", @[1'u8] & dat)
    saveSeed(
      base / "c_seg",
      "s2_dat_idx",
      @[2'u8, byte(dat.len and 0xFF), byte((dat.len shr 8) and 0xFF)] & dat & idx,
    )
    removeDir(d)

  # 3. Seeds for fuzz_codec (cowDecode + cowInspectObject)
  block:
    var ks = KitchenSink(
      i8: -42, i64: -1234567890123'i64, u8: 200, u64: 9876543210'u64,
      f32: 1.25'f32, f64: -3.14159, b: true, ch: 'Z',
      s: "hello\x00world", raw: @[1'u8, 2, 3, 255],
      arr: [1'u16, 2, 3, 4], cs: {cRed, cBlue}, he: hB,
      rg: 42, rf: 0.5, optS: Opt.some("present"),
      optI: Opt.some(Inner(name: "in", vals: @[1'i32, -2, 3], flag: true)),
      tup: ("t", 99'u32, false),
    )
    ks.tab["k1"] = @[10'i32, 20]
    ks.otab[1'i64] = "one"
    ks.otab[-5'i64] = "neg"
    saveSeed(base / "c_codec", "ks_full", cowEncode(ks))
    let ksMin = KitchenSink(he: hA, rg: 10, rf: 0.0)
    saveSeed(base / "c_codec", "ks_min", cowEncode(ksMin))

  # 4. Seeds for fuzz_zonemap (decodeZoneMaps + matches + round-trip)
  block:
    var zm1 = initZoneMap(1'u64, @[("tag", 16, 0.01), ("acct", 8, 0.05)])
    zm1.observeRecord()
    zm1.observeInt(-100'i64)
    zm1.observeInt(500'i64)
    zm1.observeKey("alpha")
    zm1.observeKey("omega")
    zm1.observeField("tag", "urgent")
    zm1.observeField("acct", "alice")
    let zm2 = initZoneMap(2'u64)
    let enc = encodeZoneMaps([zm1, zm2])
    saveSeed(base / "c_zm", "zm_raw", @[0'u8] & enc)
    saveSeed(base / "c_zm", "zm_fix", @[1'u8] & enc)

  # 5. Seeds for fuzz_keyenc_btree (KeyDecoder + differential CoW BTree)
  block:
    var e = newKeyEncoder()
    e.addString("hello")
    e.addBytes(@[1'u8, 0, 2])
    e.addU64(12345'u64)
    e.addI64(-999'i64)
    e.addF64(-0.5)
    e.addBool(true)
    e.addDescU64(77'u64)
    e.addDescI64(88'i64)
    e.addDescF64(1.5)
    e.addDescString("desc")
    saveSeed(base / "c_kb", "ke_full", @[0'u8] & cowBytes(e.toKey()))
    saveSeed(base / "c_kb", "bt_ops", @[1'u8, 0, 1, 97, 2, 1, 98, 3, 4, 1, 97, 5])

main()
