## Pure-Nim IEEE 802.3 CRC32 (slicing-by-8 table-driven, `{.raises: [].}`, zero external deps).

{.push raises: [].}

func makeCrcTables(): array[8, array[256, uint32]] =
  for i in 0'u32 ..< 256'u32:
    var c = i
    for _ in 0 ..< 8:
      if (c and 1'u32) != 0'u32:
        c = 0xEDB88320'u32 xor (c shr 1)
      else:
        c = c shr 1
    result[0][i] = c
  for t in 1 ..< 8:
    for i in 0 ..< 256:
      let prev = result[t - 1][i]
      result[t][i] = (prev shr 8) xor result[0][prev and 0xFF'u32]

const CrcTables = makeCrcTables()

func crc32Update*(crc: uint32, data: ptr UncheckedArray[byte], len: int): uint32 {.inline.} =
  ## Updates a running inverted IEEE 802.3 CRC32 accumulator over `len` raw bytes at `data`.
  if len <= 0:
    return crc
  var c = crc
  var i = 0
  let limit = len - 8
  while i <= limit:
    let b0 = uint32(data[i])
    let b1 = uint32(data[i + 1])
    let b2 = uint32(data[i + 2])
    let b3 = uint32(data[i + 3])
    let lo = c xor (b0 or (b1 shl 8) or (b2 shl 16) or (b3 shl 24))
    let b4 = uint32(data[i + 4])
    let b5 = uint32(data[i + 5])
    let b6 = uint32(data[i + 6])
    let b7 = uint32(data[i + 7])
    c =
      CrcTables[7][lo and 0xFF'u32] xor
      CrcTables[6][(lo shr 8) and 0xFF'u32] xor
      CrcTables[5][(lo shr 16) and 0xFF'u32] xor
      CrcTables[4][lo shr 24] xor
      CrcTables[3][b4] xor
      CrcTables[2][b5] xor
      CrcTables[1][b6] xor
      CrcTables[0][b7]
    i += 8
  while i < len:
    c = CrcTables[0][(c xor uint32(data[i])) and 0xFF'u32] xor (c shr 8)
    inc i
  c

func crc32Update*(crc: uint32, data: openArray[byte]): uint32 {.inline.} =
  ## Updates a running inverted IEEE 802.3 CRC32 accumulator (start from
  ## `0xFFFFFFFF'u32`, finalize with `not crc`) over `data`.
  if data.len == 0:
    return crc
  crc32Update(crc, cast[ptr UncheckedArray[byte]](unsafeAddr data[0]), data.len)

func crc32*(data: openArray[byte]): uint32 {.inline.} =
  ## Computes the IEEE 802.3 CRC32 checksum of `data`.
  not crc32Update(0xFFFFFFFF'u32, data)

func crc32*(data: ptr UncheckedArray[byte], len: int): uint32 {.inline.} =
  ## Computes the IEEE 802.3 CRC32 checksum of `len` raw bytes at `data`.
  not crc32Update(0xFFFFFFFF'u32, data, len)

func crc32*(s: string): uint32 {.inline.} =
  ## Computes the IEEE 802.3 CRC32 checksum of raw string bytes `s`.
  if s.len == 0:
    return 0'u32
  not crc32Update(0xFFFFFFFF'u32, cast[ptr UncheckedArray[byte]](unsafeAddr s[0]), s.len)
