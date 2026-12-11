## Pure-Nim IEEE 802.3 CRC32 (table-driven, `{.raises: [].}`, zero external deps).

{.push raises: [].}

func makeCrcTable(): array[256, uint32] =
  for i in 0'u32 ..< 256'u32:
    var c = i
    for _ in 0 ..< 8:
      if (c and 1'u32) != 0'u32:
        c = 0xEDB88320'u32 xor (c shr 1)
      else:
        c = c shr 1
    result[i] = c

const CrcTable = makeCrcTable()

func crc32Update*(crc: uint32, data: openArray[byte]): uint32 {.inline.} =
  ## Updates a running inverted IEEE 802.3 CRC32 accumulator (start from
  ## `0xFFFFFFFF'u32`, finalize with `not crc`) over `data`.
  var c = crc
  for b in data:
    c = CrcTable[(c xor uint32(b)) and 0xFF'u32] xor (c shr 8)
  c

func crc32Update*(crc: uint32, data: ptr UncheckedArray[byte], len: int): uint32 {.inline.} =
  ## Updates a running inverted IEEE 802.3 CRC32 accumulator over `len` raw bytes at `data`.
  var c = crc
  for i in 0 ..< len:
    c = CrcTable[(c xor uint32(data[i])) and 0xFF'u32] xor (c shr 8)
  c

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
