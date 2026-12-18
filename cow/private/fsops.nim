## Low-level OS durability & locking primitives shared by `cow/volume` and
## `cow/segments` (`cow/private/fsops.nim`).
##
## Uses direct checked OS file descriptors (`open`/`write`/`pread`/`fsync`/
## `ftruncate`/`flock` on POSIX with `O_CLOEXEC` and `EINTR` retry loops;
## `CreateFileW`/`WriteFile`/`ReadFile`/`FlushFileBuffers`/`SetEndOfFile`/
## `MoveFileExW` on Windows) — never Nim's stdio `flushFile` (which discards
## `fflush` errors on `ENOSPC`).

{.push raises: [].}

import std/[os, typetraits]
import results
import ../types

export results

when defined(linux) and sizeof(int) == 4:
  {.passC: "-D_FILE_OFFSET_BITS=64".}

when defined(posix):
  import std/posix
elif defined(windows):
  import std/widestrs
  from std/winlean import BY_HANDLE_FILE_INFORMATION, getFileInformationByHandle

when defined(posix):
  var
    cLockEx {.importc: "LOCK_EX", header: "<sys/file.h>".}: cint
    cLockSh {.importc: "LOCK_SH", header: "<sys/file.h>".}: cint
    cLockNb {.importc: "LOCK_NB", header: "<sys/file.h>".}: cint
    cLockUn {.importc: "LOCK_UN", header: "<sys/file.h>".}: cint

  var cOCloexec {.importc: "O_CLOEXEC", header: "<fcntl.h>".}: cint
  when defined(macosx):
    var cFFullFsync {.importc: "F_FULLFSYNC", header: "<fcntl.h>".}: cint
    proc cFcntl(fd: cint, cmd: cint): cint {.importc: "fcntl", header: "<fcntl.h>", varargs.}
  proc cFlock(fd: cint, operation: cint): cint {.importc: "flock", header: "<sys/file.h>".}
  proc cRename(oldname, newname: cstring): cint {.importc: "rename", header: "<stdio.h>".}
  proc cFtruncate(fd: cint, length: Off): cint {.importc: "ftruncate", header: "<unistd.h>".}

  proc errnoToKind(e: cint): CowErrorKind {.inline.} =
    if e == ENOSPC or e == EDQUOT:
      cowFull
    elif e == ENOENT:
      cowNotFound
    elif e == EROFS:
      cowReadOnly
    else:
      cowIo
elif defined(windows):
  type
    WinHandle = pointer
    WinOverlapped = object
      internal: uint
      internalHigh: uint
      offsetLow: uint32
      offsetHigh: uint32
      hEvent: WinHandle

  const
    InvalidHandleValue = cast[WinHandle](-1)
    GenericRead = 0x80000000'u32
    GenericWrite = 0x40000000'u32
    FileShareRead = 0x1'u32
    FileShareWrite = 0x2'u32
    FileShareDelete = 0x4'u32
    CreateNew = 1'u32
    CreateAlways = 2'u32
    OpenExisting = 3'u32
    OpenAlways = 4'u32
    FileAttributeNormal = 0x80'u32
    FileFlagBackupSemantics = 0x02000000'u32
    FileAttributeDirectory = 0x10'u32
    InvalidFileAttributes = 0xFFFFFFFF'u32
    MoveFileReplaceExisting = 0x1'u32
    MoveFileWriteThrough = 0x8'u32
    FileBegin = 0'u32
    FileEnd = 2'u32
    ErrFileNotFound = 2'u32
    ErrPathNotFound = 3'u32
    ErrAccessDenied = 5'u32
    ErrWriteProtect = 19'u32
    ErrSharingViolation = 32'u32
    ErrLockViolation = 33'u32
    ErrHandleDiskFull = 39'u32
    ErrDiskFull = 112'u32

  proc winGetLastError(): uint32 {.importc: "GetLastError", stdcall, dynlib: "kernel32".}
  proc winCreateFileW(
      lpFileName: WideCString,
      dwDesiredAccess: uint32,
      dwShareMode: uint32,
      lpSecurityAttributes: pointer,
      dwCreationDisposition: uint32,
      dwFlagsAndAttributes: uint32,
      hTemplateFile: WinHandle,
  ): WinHandle {.importc: "CreateFileW", stdcall, dynlib: "kernel32".}
  proc winCloseHandle(h: WinHandle): int32 {.importc: "CloseHandle", stdcall, dynlib: "kernel32".}
  proc winReadFile(
      hFile: WinHandle,
      lpBuffer: pointer,
      nNumberOfBytesToRead: uint32,
      lpNumberOfBytesRead: ptr uint32,
      lpOverlapped: ptr WinOverlapped,
  ): int32 {.importc: "ReadFile", stdcall, dynlib: "kernel32".}
  proc winWriteFile(
      hFile: WinHandle,
      lpBuffer: pointer,
      nNumberOfBytesToWrite: uint32,
      lpNumberOfBytesWritten: ptr uint32,
      lpOverlapped: ptr WinOverlapped,
  ): int32 {.importc: "WriteFile", stdcall, dynlib: "kernel32".}
  proc winFlushFileBuffers(hFile: WinHandle): int32 {.importc: "FlushFileBuffers", stdcall, dynlib: "kernel32".}
  proc winSetFilePointerEx(
      hFile: WinHandle,
      liDistanceToMove: int64,
      lpNewFilePointer: ptr int64,
      dwMoveMethod: uint32,
  ): int32 {.importc: "SetFilePointerEx", stdcall, dynlib: "kernel32".}
  proc winSetEndOfFile(hFile: WinHandle): int32 {.importc: "SetEndOfFile", stdcall, dynlib: "kernel32".}
  proc winGetFileSizeEx(hFile: WinHandle, lpFileSize: ptr int64): int32 {.importc: "GetFileSizeEx", stdcall, dynlib: "kernel32".}
  proc winMoveFileExW(
      lpExistingFileName, lpNewFileName: WideCString, dwFlags: uint32
  ): int32 {.importc: "MoveFileExW", stdcall, dynlib: "kernel32".}
  proc winDeleteFileW(
      lpFileName: WideCString
  ): int32 {.importc: "DeleteFileW", stdcall, dynlib: "kernel32".}
  proc winGetFileAttributesW(
      lpFileName: WideCString
  ): uint32 {.importc: "GetFileAttributesW", stdcall, dynlib: "kernel32".}
  proc winGetFullPathNameW(
      lpFileName: WideCString, nBufferLength: uint32, lpBuffer: WideCString, lpFilePart: pointer
  ): uint32 {.importc: "GetFullPathNameW", stdcall, dynlib: "kernel32".}
  proc winRemoveDirectoryW(
      lpPathName: WideCString
  ): int32 {.importc: "RemoveDirectoryW", stdcall, dynlib: "kernel32".}
  proc winSleep(dwMilliseconds: uint32) {.importc: "Sleep", stdcall, dynlib: "kernel32".}
  proc winSwitchToThread(): int32 {.importc: "SwitchToThread", stdcall, dynlib: "kernel32".}
  proc winQueryPerformanceCounter(lpPerformanceCount: ptr int64): int32 {.
    importc: "QueryPerformanceCounter", stdcall, dynlib: "kernel32"
  .}
  proc winQueryPerformanceFrequency(lpFrequency: ptr int64): int32 {.
    importc: "QueryPerformanceFrequency", stdcall, dynlib: "kernel32"
  .}

  func winErrToKind(e: uint32, isLockOp = false): CowErrorKind {.inline.} =
    if e == ErrDiskFull or e == ErrHandleDiskFull:
      cowFull
    elif e == ErrFileNotFound or e == ErrPathNotFound:
      cowNotFound
    elif isLockOp and (e == ErrSharingViolation or e == ErrLockViolation):
      cowAlreadyLocked
    elif e == ErrWriteProtect:
      cowReadOnly
    else:
      cowIo

type
  DirLock* = object
    active*: bool
    when defined(posix):
      fd: cint
    elif defined(windows):
      handle: WinHandle

  OsOpenMode* = enum
    omRead             ## Existing file, read-only.
    omReadWrite        ## Existing file, read+write.
    omReadWriteCreate  ## Create if missing, read+write (do not truncate).
    omAppendExisting   ## Append to an existing file, fail if missing.
    omAppendCreate     ## Create if missing, write/append (seek to end).
    omWriteTruncCreate ## Create or truncate to 0, write-only.
    omCreateExclusive  ## Create a new file, write-only. Fail if the name exists, also as a symbolic link.

  OsFile* = object
    open*: bool
    when defined(posix):
      fd*: cint
    elif defined(windows):
      handle*: WinHandle
    when defined(cowFaultHooks):
      pathLen: uint16
      pathBuf: array[512, char]

static:
  doAssert supportsCopyMem(OsFile)

when defined(cowFaultHooks):
  proc setOsFilePath(f: var OsFile, path: string) {.inline.} =
    let n = min(path.len, f.pathBuf.len)
    f.pathLen = uint16(n)
    if n > 0:
      # Preserve the trailing suffix if a path exceeds the inline buffer so
      # filename/suffix fault matchers remain exact.
      let start = path.len - n
      copyMem(addr f.pathBuf[0], unsafeAddr path[start], n)

  proc osFilePath(f: OsFile): string {.inline.} =
    let n = int(f.pathLen)
    if n == 0:
      return ""
    result = newString(n)
    copyMem(addr result[0], unsafeAddr f.pathBuf[0], n)

when defined(cowFaultHooks):
  type
    FsFaultOp* = enum
      ffCreate
      ffWrite
      ffSync
      ffFsyncDir
      ffTruncate
      ffRename
      ffUnlink

    FsFaultHook* = proc(
      op: FsFaultOp, path: string, extra: string, arg: int64
    ): Result[void, CowError] {.gcsafe, raises: [].}

    FsTraceHook* = proc(
      op: FsFaultOp, path: string, data: openArray[byte], extra: string, arg: int64
    ) {.gcsafe, raises: [].}

    FsPartialWriteHook* = proc(
      path: string, totalLen: int
    ): int {.gcsafe, raises: [].}

    FsReadHook* = proc(
      path: string, offset: int64, length: int
    ) {.gcsafe, raises: [].}
      ## Runs just before each positional read. A test can change the file or
      ## the store there, to put an event between the steps of a reader.

  var
    gFsFaultHook: FsFaultHook
    gFsTraceHook: FsTraceHook
    gFsPartialWriteHook: FsPartialWriteHook
    gFsReadHook: FsReadHook

  proc setFsFaultHook*(h: FsFaultHook) {.gcsafe.} =
    {.cast(gcsafe).}:
      gFsFaultHook = h

  proc setFsTraceHook*(h: FsTraceHook) {.gcsafe.} =
    {.cast(gcsafe).}:
      gFsTraceHook = h

  proc setFsPartialWriteHook*(h: FsPartialWriteHook) {.gcsafe.} =
    {.cast(gcsafe).}:
      gFsPartialWriteHook = h

  proc setFsReadHook*(h: FsReadHook) {.gcsafe.} =
    {.cast(gcsafe).}:
      gFsReadHook = h

  proc checkFsPartialWrite(path: string, totalLen: int): int {.inline, gcsafe.} =
    {.cast(gcsafe).}:
      if not gFsPartialWriteHook.isNil:
        return gFsPartialWriteHook(path, totalLen)
    0

  proc checkFsFault(op: FsFaultOp, path: string, extra = "", arg = 0'i64): Result[void, CowError] {.inline, gcsafe.} =
    {.cast(gcsafe).}:
      if not gFsFaultHook.isNil:
        return gFsFaultHook(op, path, extra, arg)
    ok()

  proc emitFsTrace(op: FsFaultOp, path: string, data: openArray[byte], extra = "", arg = 0'i64) {.inline, gcsafe.} =
    {.cast(gcsafe).}:
      if not gFsTraceHook.isNil:
        gFsTraceHook(op, path, data, extra, arg)

  proc emitFsTraceEmpty(op: FsFaultOp, path: string, extra = "", arg = 0'i64) {.inline, gcsafe.} =
    var empty: array[0, byte]
    emitFsTrace(op, path, empty, extra, arg)

proc fsyncFd*(fd: cint): Result[void, CowError] =
  when defined(posix):
    when defined(macosx):
      while true:
        let rc = cFcntl(fd, cFFullFsync)
        if rc == 0:
          return ok()
        let e = errno
        if e == EINTR:
          continue
        if e == ENOTSUP or e == EINVAL:
          break
        return err(cowErr(errnoToKind(e), "fcntl(F_FULLFSYNC) failed (errno=" & $e & ")"))
    while true:
      let rc = posix.fsync(fd)
      if rc == 0:
        return ok()
      let e = errno
      if e == EINTR:
        continue
      return err(cowErr(errnoToKind(e), "fsync failed (errno=" & $e & ")"))
  else:
    ok()

when defined(windows):
  proc seekAppendEnd*(f: OsFile): Result[void, CowError] =
    var newPos = 0'i64
    if winSetFilePointerEx(f.handle, 0'i64, addr newPos, FileEnd) == 0:
      let e = winGetLastError()
      return err(cowErr(winErrToKind(e), "cannot seek to end of file (winerr=" & $e & ")"))
    ok()

proc openOsFile*(path: string, mode: OsOpenMode): Result[OsFile, CowError] =
  ## Opens a raw OS file descriptor (`O_CLOEXEC` on POSIX, shared read/write on Windows).
  when defined(cowFaultHooks):
    if mode in {omReadWriteCreate, omAppendCreate, omWriteTruncCreate, omCreateExclusive}:
      let fh = checkFsFault(ffCreate, path, arg = ord(mode).int64)
      if fh.isErr:
        return err(fh.error)
  when defined(posix):
    let flags =
      case mode
      of omRead: O_RDONLY or cOCloexec
      of omReadWrite: O_RDWR or cOCloexec
      of omReadWriteCreate: O_RDWR or O_CREAT or cOCloexec
      of omAppendExisting: O_RDWR or O_APPEND or cOCloexec
      of omAppendCreate: O_RDWR or O_CREAT or O_APPEND or cOCloexec
      of omWriteTruncCreate: O_WRONLY or O_CREAT or O_TRUNC or cOCloexec
      of omCreateExclusive: O_WRONLY or O_CREAT or O_EXCL or cOCloexec
    while true:
      let fd = posix.open(path.cstring, flags, Mode(0o644))
      if fd >= 0:
        when defined(cowFaultHooks):
          if mode in {omReadWriteCreate, omAppendCreate, omWriteTruncCreate, omCreateExclusive}:
            emitFsTraceEmpty(ffCreate, path, arg = ord(mode).int64)
          var outFile = OsFile(open: true, fd: fd)
          outFile.setOsFilePath(path)
          return ok(outFile)
        else:
          return ok(OsFile(open: true, fd: fd))
      let e = errno
      if e == EINTR:
        continue
      return err(cowErr(errnoToKind(e), "cannot open `" & path & "` (errno=" & $e & ")"))
  elif defined(windows):
    let wPath = newWideCString(path)
    let access =
      case mode
      of omRead: GenericRead
      of omWriteTruncCreate, omCreateExclusive: GenericWrite
      of omReadWrite, omReadWriteCreate, omAppendExisting, omAppendCreate: GenericRead or GenericWrite
    let disp =
      case mode
      of omRead, omReadWrite, omAppendExisting: OpenExisting
      of omReadWriteCreate, omAppendCreate: OpenAlways
      of omWriteTruncCreate: CreateAlways
      of omCreateExclusive: CreateNew
    let share = FileShareRead or FileShareWrite or FileShareDelete
    var h = InvalidHandleValue
    var lastErr = 0'u32
    for attempt in 0 ..< 5:
      h = winCreateFileW(wPath, access, share, nil, disp, FileAttributeNormal, nil)
      if h != InvalidHandleValue:
        break
      lastErr = winGetLastError()
      if lastErr != ErrSharingViolation and lastErr != ErrAccessDenied:
        break
      winSleep(uint32(5 * (attempt + 1)))
    if h == InvalidHandleValue:
      return err(cowErr(winErrToKind(lastErr), "cannot open `" & path & "` (winerr=" & $lastErr & ")"))
    var file = OsFile(open: true, handle: h)
    when defined(cowFaultHooks):
      file.setOsFilePath(path)
    if mode in {omAppendExisting, omAppendCreate}:
      let seek = file.seekAppendEnd()
      if seek.isErr:
        discard winCloseHandle(h)
        return err(seek.error)
    when defined(cowFaultHooks):
      if mode in {omReadWriteCreate, omAppendCreate, omWriteTruncCreate, omCreateExclusive}:
        emitFsTraceEmpty(ffCreate, path, arg = ord(mode).int64)
    ok(file)
  else:
    err(cowErr(cowIo, "unsupported platform"))

proc closeOsFile*(f: var OsFile) =
  if not f.open:
    return
  f.open = false
  when defined(posix):
    if f.fd >= 0:
      discard posix.close(f.fd)
      f.fd = -1
  elif defined(windows):
    if f.handle != nil and f.handle != InvalidHandleValue:
      discard winCloseHandle(f.handle)
      f.handle = nil

proc osFileSize*(f: OsFile, expectedPath = ""): Result[int64, CowError] =
  ## For cached descriptors also check that the directory entry still names
  ## this file. A removed or replaced file can still accept writes and fsync.
  if not f.open:
    return err(cowErr(cowClosed, "file handle is closed"))
  when defined(posix):
    var st: Stat
    if fstat(f.fd, st) != 0:
      let e = errno
      return err(cowErr(errnoToKind(e), "fstat failed (errno=" & $e & ")"))
    if expectedPath.len > 0:
      var named: Stat
      if posix.stat(expectedPath.cstring, named) != 0:
        let e = errno
        return err(cowErr(errnoToKind(e), "cannot stat `" & expectedPath & "` (errno=" & $e & ")"))
      if st.st_dev != named.st_dev or st.st_ino != named.st_ino:
        return err(cowErr(cowCorrupt, "file replaced at `" & expectedPath & "`"))
    ok(int64(st.st_size))
  elif defined(windows):
    if expectedPath.len > 0:
      let opened = openOsFile(expectedPath, omRead)
      if opened.isErr:
        return err(opened.error)
      var named = opened.value
      defer: closeOsFile(named)
      var a, b: BY_HANDLE_FILE_INFORMATION
      if getFileInformationByHandle(cast[int](f.handle), addr a) == 0 or
          getFileInformationByHandle(cast[int](named.handle), addr b) == 0:
        let e = winGetLastError()
        return err(cowErr(winErrToKind(e), "cannot check file identity (winerr=" & $e & ")"))
      if a.dwVolumeSerialNumber != b.dwVolumeSerialNumber or
          a.nFileIndexHigh != b.nFileIndexHigh or a.nFileIndexLow != b.nFileIndexLow:
        return err(cowErr(cowCorrupt, "file replaced at `" & expectedPath & "`"))
    var sz = 0'i64
    if winGetFileSizeEx(f.handle, addr sz) == 0:
      let e = winGetLastError()
      return err(cowErr(winErrToKind(e), "GetFileSizeEx failed (winerr=" & $e & ")"))
    ok(sz)
  else:
    err(cowErr(cowIo, "unsupported platform"))

proc osWriteAll*(f: OsFile, data: openArray[byte]): Result[void, CowError] =
  ## Writes every byte in `data` to `f` via checked OS write loops (retrying
  ## `EINTR` and short writes; returns `cowFull` on `ENOSPC`/`EDQUOT`).
  if not f.open:
    return err(cowErr(cowClosed, "file handle is closed"))
  if data.len == 0:
    return ok()
  when defined(cowFaultHooks):
    let fh = checkFsFault(ffWrite, f.osFilePath(), arg = int64(data.len))
    if fh.isErr:
      return fh
    var partialLimit = data.len
    var hasPartialErr = false
    var partialErrKind = cowFull
    if data.len > 1:
      let pReq = checkFsPartialWrite(f.osFilePath(), data.len)
      if pReq > 0 and pReq < data.len:
        partialLimit = pReq
        hasPartialErr = true
        partialErrKind = cowFull
      elif pReq < 0 and (-pReq) < data.len:
        partialLimit = -pReq
        hasPartialErr = true
        partialErrKind = cowIo
  else:
    let partialLimit = data.len
  when defined(posix):
    var written = 0
    while written < partialLimit:
      let n = posix.write(f.fd, unsafeAddr data[written], partialLimit - written)
      if n > 0:
        written += int(n)
      elif n < 0:
        let e = errno
        if e == EINTR:
          continue
        return err(cowErr(errnoToKind(e), "write failed (errno=" & $e & ")"))
      else:
        return err(cowErr(cowIo, "short write returned 0 bytes"))
    when defined(cowFaultHooks):
      emitFsTrace(ffWrite, f.osFilePath(), data.toOpenArray(0, partialLimit - 1), arg = int64(partialLimit))
      if hasPartialErr:
        return err(cowErr(partialErrKind, "injected partial write failure after " & $partialLimit & "/" & $data.len & " bytes"))
    ok()
  elif defined(windows):
    var written = 0
    while written < partialLimit:
      let chunk = uint32(min(partialLimit - written, 0x4000_0000))
      var didWrite = 0'u32
      if winWriteFile(f.handle, unsafeAddr data[written], chunk, addr didWrite, nil) == 0:
        let e = winGetLastError()
        return err(cowErr(winErrToKind(e), "WriteFile failed (winerr=" & $e & ")"))
      if didWrite == 0'u32:
        return err(cowErr(cowIo, "WriteFile wrote 0 bytes"))
      written += int(didWrite)
    when defined(cowFaultHooks):
      emitFsTrace(ffWrite, f.osFilePath(), data.toOpenArray(0, partialLimit - 1), arg = int64(partialLimit))
      if hasPartialErr:
        return err(cowErr(partialErrKind, "injected partial write failure after " & $partialLimit & "/" & $data.len & " bytes"))
    ok()
  else:
    err(cowErr(cowIo, "unsupported platform"))

proc osPwriteAll*(
    f: OsFile, data: openArray[byte], offset: int64
): Result[void, CowError] =
  ## Positional checked write of every byte in `data` starting at `offset`
  ## (used to re-dirty unconfirmed segment ranges in place before `osSync` after
  ## a failed `fsync` so Linux clean-page amnesia can never re-certify lost data).
  if not f.open:
    return err(cowErr(cowClosed, "file handle is closed"))
  if offset < 0:
    return err(cowErr(cowInvalidArg, "invalid pwrite offset"))
  if data.len == 0:
    return ok()
  when defined(cowFaultHooks):
    let fh = checkFsFault(ffWrite, f.osFilePath(), arg = int64(data.len))
    if fh.isErr:
      return fh
  when defined(posix):
    var written = 0
    while written < data.len:
      let n = posix.pwrite(
        f.fd, unsafeAddr data[written], data.len - written, Off(offset + int64(written))
      )
      if n > 0:
        written += int(n)
      elif n < 0:
        let e = errno
        if e == EINTR:
          continue
        return err(cowErr(errnoToKind(e), "pwrite failed (errno=" & $e & ")"))
      else:
        return err(cowErr(cowIo, "short pwrite returned 0 bytes"))
    when defined(cowFaultHooks):
      emitFsTrace(ffWrite, f.osFilePath(), data, extra = "pwrite", arg = offset)
    ok()
  elif defined(windows):
    var written = 0
    while written < data.len:
      let chunk = uint32(min(data.len - written, 0x4000_0000))
      let curOff = uint64(offset + int64(written))
      var ov = WinOverlapped(
        offsetLow: uint32(curOff and 0xFFFF_FFFF'u64),
        offsetHigh: uint32(curOff shr 32),
      )
      var didWrite = 0'u32
      if winWriteFile(f.handle, unsafeAddr data[written], chunk, addr didWrite, addr ov) == 0:
        let e = winGetLastError()
        return err(cowErr(winErrToKind(e), "WriteFile(pwrite) failed (winerr=" & $e & ")"))
      if didWrite == 0'u32:
        return err(cowErr(cowIo, "WriteFile(pwrite) wrote 0 bytes"))
      written += int(didWrite)
    when defined(cowFaultHooks):
      emitFsTrace(ffWrite, f.osFilePath(), data, extra = "pwrite", arg = offset)
    ok()
  else:
    err(cowErr(cowIo, "unsupported platform"))

proc osPreadUpTo*(
    f: OsFile, dst: ptr byte, length: int, offset: int64
): Result[int, CowError] =
  ## Reads up to `length` bytes starting at `offset` (retrying `EINTR` and short
  ## reads until either `length` bytes are read or EOF is reached). Returns
  ## `ok(bytesRead)` where `bytesRead < length` strictly indicates EOF (never an
  ## OS I/O error), and returns `err(CowError)` strictly on OS read errors.
  if not f.open:
    return err(cowErr(cowClosed, "file handle is closed"))
  if length < 0 or offset < 0:
    return err(cowErr(cowInvalidArg, "invalid pread range"))
  if length == 0:
    return ok(0)
  when defined(cowFaultHooks):
    {.cast(gcsafe).}:
      if not gFsReadHook.isNil:
        gFsReadHook(f.osFilePath(), offset, length)
  when defined(posix):
    let dstArr = cast[ptr UncheckedArray[byte]](dst)
    var got = 0
    while got < length:
      let n = posix.pread(f.fd, addr dstArr[got], length - got, Off(offset + int64(got)))
      if n > 0:
        got += int(n)
      elif n == 0:
        break
      else:
        let e = errno
        if e == EINTR:
          continue
        return err(cowErr(errnoToKind(e), "pread failed (errno=" & $e & ")"))
    ok(got)
  elif defined(windows):
    const WinErrorHandleEof = 38'u32
    let dstArr = cast[ptr UncheckedArray[byte]](dst)
    var got = 0
    while got < length:
      let chunk = uint32(min(length - got, 0x4000_0000))
      let curOff = uint64(offset + int64(got))
      var ov = WinOverlapped(
        offsetLow: uint32(curOff and 0xFFFF_FFFF'u64),
        offsetHigh: uint32(curOff shr 32),
      )
      var didRead = 0'u32
      if winReadFile(f.handle, addr dstArr[got], chunk, addr didRead, addr ov) == 0:
        let e = winGetLastError()
        if e == WinErrorHandleEof:
          break
        return err(cowErr(winErrToKind(e), "ReadFile failed (winerr=" & $e & ")"))
      if didRead == 0'u32:
        break
      got += int(didRead)
    ok(got)
  else:
    err(cowErr(cowIo, "unsupported platform"))

proc osPreadExact*(
    f: OsFile, dst: ptr byte, length: int, offset: int64
): Result[void, CowError] =
  ## Reads exactly `length` bytes starting at `offset` (retrying `EINTR` and
  ## short reads; returns `cowIo` on unexpected EOF or error).
  let r = osPreadUpTo(f, dst, length, offset)
  if r.isErr:
    return err(r.error)
  if r.value < length:
    return err(cowErr(cowIo, "unexpected EOF during pread"))
  ok()

proc osReadExact*(f: OsFile, dst: ptr byte, length: int): Result[void, CowError] =
  ## Sequentially reads exactly `length` bytes from `f`'s current offset.
  if not f.open:
    return err(cowErr(cowClosed, "file handle is closed"))
  if length < 0:
    return err(cowErr(cowInvalidArg, "invalid read length"))
  if length == 0:
    return ok()
  when defined(posix):
    let dstArr = cast[ptr UncheckedArray[byte]](dst)
    var got = 0
    while got < length:
      let n = posix.read(f.fd, addr dstArr[got], length - got)
      if n > 0:
        got += int(n)
      elif n == 0:
        return err(cowErr(cowIo, "unexpected EOF during read"))
      else:
        let e = errno
        if e == EINTR:
          continue
        return err(cowErr(errnoToKind(e), "read failed (errno=" & $e & ")"))
    ok()
  elif defined(windows):
    let dstArr = cast[ptr UncheckedArray[byte]](dst)
    var got = 0
    while got < length:
      let chunk = uint32(min(length - got, 0x4000_0000))
      var didRead = 0'u32
      if winReadFile(f.handle, addr dstArr[got], chunk, addr didRead, nil) == 0:
        let e = winGetLastError()
        return err(cowErr(winErrToKind(e), "ReadFile failed (winerr=" & $e & ")"))
      if didRead == 0'u32:
        return err(cowErr(cowIo, "unexpected EOF during ReadFile"))
      got += int(didRead)
    ok()
  else:
    err(cowErr(cowIo, "unsupported platform"))

proc osSync*(f: OsFile): Result[void, CowError] =
  if not f.open:
    return err(cowErr(cowClosed, "file handle is closed"))
  when defined(cowFaultHooks):
    let fh = checkFsFault(ffSync, f.osFilePath())
    if fh.isErr:
      return fh
  when defined(posix):
    let r = fsyncFd(f.fd)
    if r.isErr:
      return r
    when defined(cowFaultHooks):
      emitFsTraceEmpty(ffSync, f.osFilePath())
    ok()
  elif defined(windows):
    if winFlushFileBuffers(f.handle) == 0:
      let e = winGetLastError()
      return err(cowErr(winErrToKind(e), "FlushFileBuffers failed (winerr=" & $e & ")"))
    when defined(cowFaultHooks):
      emitFsTraceEmpty(ffSync, f.osFilePath())
    ok()
  else:
    ok()

proc osTruncate*(f: OsFile, validBytes: int64): Result[void, CowError] =
  ## Truncates `f` in place to `validBytes` and seeks to end.
  if not f.open:
    return err(cowErr(cowClosed, "file handle is closed"))
  if validBytes < 0:
    return err(cowErr(cowInvalidArg, "negative truncate length"))
  when defined(cowFaultHooks):
    let fh = checkFsFault(ffTruncate, f.osFilePath(), arg = validBytes)
    if fh.isErr:
      return fh
  when defined(posix):
    while true:
      let rc = cFtruncate(f.fd, Off(validBytes))
      if rc == 0:
        break
      let e = errno
      if e == EINTR:
        continue
      return err(cowErr(errnoToKind(e), "ftruncate failed (errno=" & $e & ")"))
    discard posix.lseek(f.fd, Off(validBytes), SEEK_SET)
    when defined(cowFaultHooks):
      emitFsTraceEmpty(ffTruncate, f.osFilePath(), arg = validBytes)
    ok()
  elif defined(windows):
    var newPos = 0'i64
    if winSetFilePointerEx(f.handle, validBytes, addr newPos, FileBegin) == 0:
      let e = winGetLastError()
      return err(cowErr(winErrToKind(e), "SetFilePointerEx failed (winerr=" & $e & ")"))
    if winSetEndOfFile(f.handle) == 0:
      let e = winGetLastError()
      return err(cowErr(winErrToKind(e), "SetEndOfFile failed (winerr=" & $e & ")"))
    when defined(cowFaultHooks):
      emitFsTraceEmpty(ffTruncate, f.osFilePath(), arg = validBytes)
    ok()
  else:
    err(cowErr(cowIo, "unsupported platform"))

proc fsyncDir*(dir: string): Result[void, CowError] =
  ## Persists directory entry mutations (`rename`, `unlink`, new files) on POSIX.
  if dir.len == 0:
    return ok()
  when defined(cowFaultHooks):
    let fh = checkFsFault(ffFsyncDir, dir)
    if fh.isErr:
      return fh
  when defined(posix):
    var fd: cint = -1
    while true:
      fd = posix.open(dir.cstring, O_RDONLY or cOCloexec)
      if fd >= 0:
        break
      let e = errno
      if e == EINTR:
        continue
      return err(
        cowErr(errnoToKind(e), "cannot open directory `" & dir & "` for fsync (errno=" & $e & ")")
      )
    defer:
      discard posix.close(fd)
    when defined(macosx):
      while true:
        let rc = cFcntl(fd, cFFullFsync)
        if rc == 0:
          when defined(cowFaultHooks):
            emitFsTraceEmpty(ffFsyncDir, dir)
          return ok()
        let e = errno
        if e == EINTR:
          continue
        if e == ENOTSUP or e == EINVAL:
          break
        return err(
          cowErr(errnoToKind(e), "fcntl(F_FULLFSYNC) on directory `" & dir & "` failed (errno=" & $e & ")")
        )
    while true:
      let rc = posix.fsync(fd)
      if rc == 0:
        when defined(cowFaultHooks):
          emitFsTraceEmpty(ffFsyncDir, dir)
        return ok()
      let e = errno
      if e == EINTR:
        continue
      # Some virtual filesystems (e.g. tmpfs/FUSE) return EINVAL/ENOTSUP for dir
      # fsync. Never swallow EROFS (ext4 errors=remount-ro) or EBADF.
      if e == EINVAL or e == ENOTSUP:
        when defined(cowFaultHooks):
          emitFsTraceEmpty(ffFsyncDir, dir)
        return ok()
      return err(
        cowErr(errnoToKind(e), "fsync on directory `" & dir & "` failed (errno=" & $e & ")")
      )
  else:
    when defined(cowFaultHooks):
      emitFsTraceEmpty(ffFsyncDir, dir)
    ok()

when defined(windows):
  proc winFullPath(path: string): Result[string, CowError] =
    ## Resolves `path` with `GetFullPathNameW`. This also resolves a path
    ## relative to the root of the current drive (`\db`) and a path relative
    ## to the current directory of a drive (`D:db`), which `absolutePath`
    ## keeps as they are.
    let wPath = newWideCString(path)
    var cap = 512'u32
    for attempt in 0 ..< 4:
      var buf = newWideCString(int(cap))
      let n = winGetFullPathNameW(wPath, cap + 1'u32, buf, nil)
      if n == 0'u32:
        let e = winGetLastError()
        return err(cowErr(winErrToKind(e), "cannot resolve `" & path & "` (winerr=" & $e & ")"))
      if n <= cap:
        return ok($buf)
      cap = n
    err(cowErr(cowIo, "cannot resolve `" & path & "`: the path keeps growing"))

proc resolveStoreDir*(dir: string): Result[string, CowError] =
  ## Returns the absolute, normalized form of `dir` (`""` stays `""`). Stores
  ## use it before they create, lock, delete or remember the directory, so a
  ## later change of the current directory (or, on Windows, of the current
  ## drive) cannot move them.
  if dir.len == 0:
    return ok("")
  when defined(windows):
    let full = winFullPath(dir)
    if full.isErr:
      return err(full.error)
    try:
      ok(normalizedPath(full.value))
    except CatchableError as e:
      err(cowErr(cowIo, "cannot resolve directory `" & dir & "`: " & e.msg))
  else:
    try:
      ok(normalizedPath(absolutePath(dir)))
    except CatchableError as e:
      err(cowErr(cowIo, "cannot resolve directory `" & dir & "`: " & e.msg))

proc removeEmptyDir(dir: string): bool =
  ## Removes `dir` only if it is empty. Never removes its contents.
  when defined(posix):
    posix.rmdir(dir.cstring) == 0
  elif defined(windows):
    winRemoveDirectoryW(newWideCString(dir)) != 0
  else:
    false

proc createDirDurable*(dir: string): Result[void, CowError] =
  ## Creates `dir` and each missing ancestor. Then it syncs the parent of each
  ## new directory, so that the new entries survive a power loss. Returns the
  ## first `fsyncDir` error. `dir` must be absolute.
  ##
  ## If a sync fails, it tries to remove the empty directories that it made.
  ## Then a retry makes them again and syncs their parents again. Callers also
  ## sync the parent of a store directory that has no data yet (see
  ## `openVolume` and `openSegmentStore`), because the removal can fail.
  var missing: seq[string]
  var cur = dir
  try:
    while cur.len > 0 and not dirExists(cur):
      missing.add(cur)
      let parent = parentDir(cur)
      if parent == cur or parent.len == 0:
        break
      cur = parent
    if missing.len == 0:
      return ok()
    os.createDir(dir)
  except CatchableError as e:
    return err(cowErr(cowIo, "cannot create directory `" & dir & "`: " & e.msg))
  # Sync from the top new directory down to `dir`.
  for i in countdown(missing.len - 1, 0):
    let parent = parentDir(missing[i])
    let dr = fsyncDir(if parent.len > 0: parent else: ".")
    if dr.isErr:
      # `missing` starts with the deepest directory.
      for j in 0 ..< missing.len:
        if not removeEmptyDir(missing[j]):
          break
      return err(cowErr(dr.error.kind, "cannot sync new directory `" & missing[i] & "`: " & $dr.error))
  ok()

type FileIdentity* = object
  ## The identity of a file or a directory, independent of its path.
  dev*: uint64 ## Device (POSIX `st_dev`) or volume serial number (Windows).
  ino*: uint64 ## Inode (POSIX `st_ino`) or file index (Windows).

func zeroExtendU64*[T: SomeInteger](x: T): uint64 {.inline.} =
  ## Returns the bits of `x` as a `uint64`, with zero extension. Some
  ## platforms declare a file identity field as a signed type. A plain
  ## `uint64(x)` of a narrow negative value extends the sign, so the result
  ## is not the unsigned value that the OS gives. This function first casts
  ## `x` to the unsigned type of the same width, so that each bit stays.
  when sizeof(T) == 8:
    cast[uint64](x)
  elif sizeof(T) == 4:
    uint64(cast[uint32](x))
  elif sizeof(T) == 2:
    uint64(cast[uint16](x))
  else:
    uint64(cast[uint8](x))

proc pathIdentity*(path: string): Result[Opt[FileIdentity], CowError] =
  ## Returns the identity of the file or directory at `path`, after symbolic
  ## links. Returns `Opt.none` if nothing exists at `path`. Two paths with the
  ## same identity name the same object, for example through a symbolic link,
  ## a hard link or a different letter case.
  when defined(posix):
    var st: Stat
    if posix.stat(path.cstring, st) != 0:
      let e = errno
      if e == ENOENT or e == ENOTDIR:
        return ok(Opt.none(FileIdentity))
      return err(cowErr(errnoToKind(e), "cannot stat `" & path & "` (errno=" & $e & ")"))
    # macOS and OpenBSD declare `st_dev` as `int32` and `st_ino` as `int`.
    ok(Opt.some(FileIdentity(dev: zeroExtendU64(st.st_dev), ino: zeroExtendU64(st.st_ino))))
  elif defined(windows):
    let share = FileShareRead or FileShareWrite or FileShareDelete
    let h = winCreateFileW(
      newWideCString(path), 0'u32, share, nil, OpenExisting, FileFlagBackupSemantics, nil
    )
    if h == InvalidHandleValue:
      let e = winGetLastError()
      if e == ErrFileNotFound or e == ErrPathNotFound:
        return ok(Opt.none(FileIdentity))
      return err(cowErr(winErrToKind(e), "cannot open `" & path & "` (winerr=" & $e & ")"))
    defer: discard winCloseHandle(h)
    var info: BY_HANDLE_FILE_INFORMATION
    if getFileInformationByHandle(cast[int](h), addr info) == 0:
      let e = winGetLastError()
      return err(cowErr(winErrToKind(e), "cannot check file identity (winerr=" & $e & ")"))
    # `winlean.DWORD` is `int32`.
    ok(Opt.some(FileIdentity(
      dev: zeroExtendU64(info.dwVolumeSerialNumber),
      ino: (zeroExtendU64(info.nFileIndexHigh) shl 32) or zeroExtendU64(info.nFileIndexLow),
    )))
  else:
    err(cowErr(cowIo, "unsupported platform"))

proc acquireDirLock*(dir: string): Result[DirLock, CowError] =
  ## Acquires an exclusive non-blocking OS lock on `<dir>/.lock` (`O_CLOEXEC`
  ## on POSIX so child processes never inherit the lock).
  if dir.len == 0:
    return ok(DirLock(active: false))
  let lockPath = dir / ".lock"
  when defined(posix):
    var fd: cint = -1
    while true:
      fd = posix.open(lockPath.cstring, O_CREAT or O_RDWR or cOCloexec, Mode(0o644))
      if fd >= 0:
        break
      let e = errno
      if e == EINTR:
        continue
      return err(
        cowErr(errnoToKind(e), "cannot open lock file `" & lockPath & "` (errno=" & $e & ")")
      )
    while true:
      let rc = cFlock(fd, cLockEx or cLockNb)
      if rc == 0:
        return ok(DirLock(active: true, fd: fd))
      let e = errno
      if e == EINTR:
        continue
      discard posix.close(fd)
      if e == EWOULDBLOCK or e == EAGAIN:
        return err(
          cowErr(cowAlreadyLocked, "directory is already locked by another handle/process: `" & dir & "`")
        )
      return err(cowErr(errnoToKind(e), "flock failed on `" & lockPath & "` (errno=" & $e & ")"))
  elif defined(windows):
    let wPath = newWideCString(lockPath)
    let h = winCreateFileW(
      wPath,
      GenericRead or GenericWrite,
      0'u32, # Exclusive: no sharing!
      nil,
      OpenAlways,
      FileAttributeNormal,
      nil,
    )
    if h == InvalidHandleValue:
      let e = winGetLastError()
      if e == ErrSharingViolation or e == ErrLockViolation:
        return err(
          cowErr(cowAlreadyLocked, "directory is already locked by another handle/process: `" & dir & "`")
        )
      return err(
        cowErr(winErrToKind(e, isLockOp = true), "cannot acquire lock on `" & lockPath & "` (winerr=" & $e & ")")
      )
    ok(DirLock(active: true, handle: h))
  else:
    ok(DirLock(active: false))

proc acquireDirLockShared*(dir: string): Result[DirLock, CowError] =
  ## Takes a shared non-blocking OS lock on an existing `<dir>/.lock` for a
  ## read-only store. It never creates the file and opens it read-only, so it
  ## works on a read-only mount. A missing `.lock` gives an inactive lock. A
  ## writer that holds the exclusive lock gives `cowAlreadyLocked`, and readers
  ## can share the lock.
  if dir.len == 0:
    return ok(DirLock(active: false))
  let lockPath = dir / ".lock"
  when defined(posix):
    var fd: cint = -1
    while true:
      fd = posix.open(lockPath.cstring, O_RDONLY or cOCloexec)
      if fd >= 0:
        break
      let e = errno
      if e == EINTR:
        continue
      if e == ENOENT:
        return ok(DirLock(active: false))
      return err(
        cowErr(errnoToKind(e), "cannot open lock file `" & lockPath & "` (errno=" & $e & ")")
      )
    while true:
      let rc = cFlock(fd, cLockSh or cLockNb)
      if rc == 0:
        return ok(DirLock(active: true, fd: fd))
      let e = errno
      if e == EINTR:
        continue
      discard posix.close(fd)
      if e == EWOULDBLOCK or e == EAGAIN:
        return err(
          cowErr(cowAlreadyLocked, "directory is locked by a writer: `" & dir & "`")
        )
      return err(cowErr(errnoToKind(e), "flock failed on `" & lockPath & "` (errno=" & $e & ")"))
  elif defined(windows):
    let wPath = newWideCString(lockPath)
    let h = winCreateFileW(
      wPath,
      GenericRead,
      FileShareRead, # Other readers can share; a writer (share mode 0) cannot.
      nil,
      OpenExisting,
      FileAttributeNormal,
      nil,
    )
    if h == InvalidHandleValue:
      let e = winGetLastError()
      if e == ErrFileNotFound or e == ErrPathNotFound:
        return ok(DirLock(active: false))
      if e == ErrSharingViolation or e == ErrLockViolation:
        return err(
          cowErr(cowAlreadyLocked, "directory is locked by a writer: `" & dir & "`")
        )
      return err(
        cowErr(winErrToKind(e, isLockOp = true), "cannot open lock file `" & lockPath & "` (winerr=" & $e & ")")
      )
    ok(DirLock(active: true, handle: h))
  else:
    ok(DirLock(active: false))

proc releaseDirLock*(dl: var DirLock) =
  if not dl.active:
    return
  dl.active = false
  when defined(posix):
    if dl.fd >= 0:
      discard cFlock(dl.fd, cLockUn)
      discard posix.close(dl.fd)
      dl.fd = -1
  elif defined(windows):
    if dl.handle != nil and dl.handle != InvalidHandleValue:
      discard winCloseHandle(dl.handle)
      dl.handle = nil

proc fileExistsStrict*(path: string): Result[bool, CowError] =
  ## Checks whether a regular (non-directory) file exists at `path`, returning
  ## `ok(false)` ONLY for genuine not-found errors (`ENOENT`/`ENOTDIR` on POSIX;
  ## `ERROR_FILE_NOT_FOUND`/`ERROR_PATH_NOT_FOUND` on Windows) and propagating
  ## all other OS errors (`EIO`, `EACCES`, `ENOMEM`, `ESTALE`, etc.) as `err`.
  when defined(posix):
    var st: Stat
    if posix.stat(path.cstring, st) == 0:
      return ok(not S_ISDIR(st.st_mode))
    let e = errno
    if e == ENOENT or e == ENOTDIR:
      return ok(false)
    return err(cowErr(errnoToKind(e), "stat on `" & path & "` failed (errno=" & $e & ")"))
  elif defined(windows):
    let wPath = newWideCString(path)
    let attrs = winGetFileAttributesW(wPath)
    if attrs == InvalidFileAttributes:
      let e = winGetLastError()
      if e == ErrFileNotFound or e == ErrPathNotFound:
        return ok(false)
      return err(cowErr(winErrToKind(e), "GetFileAttributesW on `" & path & "` failed (err=" & $e & ")"))
    return ok((attrs and FileAttributeDirectory) == 0'u32)
  else:
    ok(fileExists(path))

proc readAllBytesEx*(
    path: string, expectedSize = -1'i64
): Result[tuple[exists: bool, data: seq[byte]], CowError] =
  ## Reads all bytes from `path` via checked raw OS I/O, distinguishing a
  ## missing file (`exists = false`) from a present 0-byte file (`exists = true`),
  ## and propagating OS errors (`EIO`, `EACCES`, etc.) rather than masking them.
  var fRes = openOsFile(path, omRead)
  if fRes.isErr:
    if fRes.error.kind == cowNotFound:
      return ok((false, newSeq[byte]()))
    return err(fRes.error)
  var f = fRes.value
  defer: closeOsFile(f)
  let szRes = osFileSize(f)
  if szRes.isErr:
    return err(szRes.error)
  let sz64 = szRes.value
  if expectedSize >= 0 and sz64 != expectedSize:
    return err(cowErr(cowCorrupt, "file size changed in `" & path & "`"))
  if sz64 < 0'i64 or sz64 > int64(high(int)):
    return err(cowErr(cowFull, "file `" & path & "` exceeds addressable memory"))
  let sz = int(sz64)
  var buf = newSeq[byte](sz)
  if sz > 0:
    let r = osReadExact(f, addr buf[0], sz)
    if r.isErr:
      return err(r.error)
  ok((true, buf))

proc readAllBytes*(path: string): Result[seq[byte], CowError] =
  let r = readAllBytesEx(path)
  if r.isErr:
    return err(r.error)
  ok(r.value.data)

proc writeAllBytes*(
    path: string, data: openArray[byte], sync: bool
): Result[void, CowError] =
  var fRes = openOsFile(path, omWriteTruncCreate)
  if fRes.isErr:
    return err(fRes.error)
  var f = fRes.value
  let w = osWriteAll(f, data)
  if w.isErr:
    closeOsFile(f)
    return err(w.error)
  if sync:
    let sr = osSync(f)
    if sr.isErr:
      closeOsFile(f)
      return err(sr.error)
  closeOsFile(f)
  ok()

proc unlinkFileSafe*(path: string, syncDir = false): Result[void, CowError] =
  ## Unlinks `path` directly without a racy/lossy pre-`stat`, ignoring ONLY
  ## not-found errors (`ENOENT`) and propagating real I/O or permission errors.
  when defined(cowFaultHooks):
    let fh = checkFsFault(ffUnlink, path)
    if fh.isErr:
      return fh
  when defined(posix):
    if posix.unlink(path.cstring) == 0:
      when defined(cowFaultHooks):
        emitFsTraceEmpty(ffUnlink, path)
      if syncDir:
        return fsyncDir(parentDir(path))
      return ok()
    let e = errno
    if e == ENOENT:
      return ok()
    return err(cowErr(errnoToKind(e), "cannot remove `" & path & "` (errno=" & $e & ")"))
  elif defined(windows):
    let wPath = newWideCString(path)
    var lastErr = 0'u32
    for attempt in 0 ..< 5:
      if winDeleteFileW(wPath) != 0:
        when defined(cowFaultHooks):
          emitFsTraceEmpty(ffUnlink, path)
        if syncDir:
          return fsyncDir(parentDir(path))
        return ok()
      lastErr = winGetLastError()
      if lastErr == ErrFileNotFound or lastErr == ErrPathNotFound:
        return ok()
      if lastErr != ErrSharingViolation and lastErr != ErrAccessDenied:
        break
      winSleep(uint32(5 * (attempt + 1)))
    return err(cowErr(winErrToKind(lastErr), "cannot remove `" & path & "` (err=" & $lastErr & ")"))
  else:
    try:
      if fileExists(path):
        removeFile(path)
        when defined(cowFaultHooks):
          emitFsTraceEmpty(ffUnlink, path)
        if syncDir:
          return fsyncDir(parentDir(path))
      ok()
    except CatchableError as e:
      err(cowErr(cowIo, "cannot remove `" & path & "`: " & e.msg))

proc renameFileAtomic*(
    tmpPath, finalPath: string, unlinkSrcOnErr = true
): Result[void, CowError] =
  ## Atomically replaces `finalPath` with `tmpPath` without syncing the parent
  ## directory yet (callers may advance durable RAM metadata on success before
  ## invoking `fsyncDir`). On failure, it unlinks `tmpPath` only if
  ## `unlinkSrcOnErr` is `true`. Use `unlinkSrcOnErr = false` when `tmpPath`
  ## holds committed data that recovery still needs.
  when defined(cowFaultHooks):
    let fh = checkFsFault(ffRename, tmpPath, extra = finalPath)
    if fh.isErr:
      if unlinkSrcOnErr:
        discard unlinkFileSafe(tmpPath, syncDir = false)
      return fh
  when defined(windows):
    let wTmp = newWideCString(tmpPath)
    let wDst = newWideCString(finalPath)
    var okMove = false
    var lastErr = 0'u32
    for attempt in 0 ..< 5:
      if winMoveFileExW(wTmp, wDst, MoveFileReplaceExisting or MoveFileWriteThrough) != 0:
        okMove = true
        break
      lastErr = winGetLastError()
      if lastErr != ErrSharingViolation and lastErr != ErrAccessDenied:
        break
      winSleep(uint32(5 * (attempt + 1)))
    if not okMove:
      if unlinkSrcOnErr:
        discard unlinkFileSafe(tmpPath, syncDir = false)
      return err(
        cowErr(
          winErrToKind(lastErr),
          "cannot atomically replace `" & finalPath & "` from `" & tmpPath & "` (winerr=" & $lastErr & ")",
        )
      )
    when defined(cowFaultHooks):
      emitFsTraceEmpty(ffRename, tmpPath, extra = finalPath)
    ok()
  else:
    if cRename(tmpPath.cstring, finalPath.cstring) != 0:
      let e = errno
      if unlinkSrcOnErr:
        discard unlinkFileSafe(tmpPath, syncDir = false)
      return err(
        cowErr(
          errnoToKind(e),
          "cannot atomically rename `" & tmpPath & "` to `" & finalPath & "` (errno=" & $e & ")",
        )
      )
    when defined(cowFaultHooks):
      emitFsTraceEmpty(ffRename, tmpPath, extra = finalPath)
    ok()

proc atomicWriteFile*(
    tmpPath, finalPath: string, data: openArray[byte], sync: bool
): Result[void, CowError] =
  ## Always fsyncs `tmpPath` BEFORE renaming over `finalPath` so a power loss
  ## after rename can never expose a 0-byte target file; when `sync = true`,
  ## also fsyncs the parent directory.
  let w = writeAllBytes(tmpPath, data, sync = true)
  if w.isErr:
    discard unlinkFileSafe(tmpPath, syncDir = false)
    return w
  let r = renameFileAtomic(tmpPath, finalPath)
  if r.isErr:
    return r
  if sync:
    return fsyncDir(parentDir(finalPath))
  ok()

proc truncateFileInPlace*(
    path: string, validBytes: int64, sync = true
): Result[void, CowError] =
  ## Shrinks `path` to `validBytes` in place (never zeroes the intact prefix and
  ## never creates temp files on Windows).
  var fRes = openOsFile(path, omReadWrite)
  if fRes.isErr:
    return err(fRes.error)
  var f = fRes.value
  defer: closeOsFile(f)
  let tr = osTruncate(f, validBytes)
  if tr.isErr:
    return err(tr.error)
  if sync:
    let sr = osSync(f)
    if sr.isErr:
      return err(sr.error)
  ok()

when defined(windows):
  proc winRenameToTombstone*(srcPath, tombPath: string): Result[bool, CowError] =
    ## Renames live `srcPath` to a unique `tombPath` on Windows NTFS without
    ## deleting `srcPath` on failure. Returns `ok(false)` if `srcPath` does not
    ## exist, `ok(true)` once moved (immediately freeing `srcPath` even when
    ## another handle opened with `FILE_SHARE_DELETE` still reads the file).
    ## Retries transient `ErrSharingViolation`/`ErrAccessDenied` (e.g. antivirus).
    when defined(cowFaultHooks):
      let fh = checkFsFault(ffRename, srcPath, extra = tombPath)
      if fh.isErr:
        return err(fh.error)
    let wSrc = newWideCString(srcPath)
    let wDst = newWideCString(tombPath)
    var lastErr = 0'u32
    for attempt in 0 ..< 5:
      if winMoveFileExW(wSrc, wDst, MoveFileReplaceExisting) != 0:
        when defined(cowFaultHooks):
          emitFsTraceEmpty(ffRename, srcPath, extra = tombPath)
        return ok(true)
      lastErr = winGetLastError()
      if lastErr == ErrFileNotFound or lastErr == ErrPathNotFound:
        return ok(false)
      if lastErr != ErrSharingViolation and lastErr != ErrAccessDenied:
        break
      winSleep(uint32(5 * (attempt + 1)))
    err(
      cowErr(
        winErrToKind(lastErr),
        "cannot tombstone-rename `" & srcPath & "` to `" & tombPath & "` (winerr=" & $lastErr & ")",
      )
    )

proc osSleepUs*(us: int) {.inline, gcsafe.} =
  ## Microsecond-resolution sleep used for adaptive group-commit coalescing and
  ## fault-injection timing jitter. On Windows, avoids `Sleep(1)`'s 15.625 ms
  ## system timer tick for short waits via a `QueryPerformanceCounter` +
  ## `SwitchToThread` yield loop.
  if us <= 0:
    return
  when defined(posix):
    var req = Timespec(
      tv_sec: posix.Time(us div 1_000_000),
      tv_nsec: (us mod 1_000_000) * 1_000,
    )
    var rem: Timespec
    discard posix.nanosleep(req, rem)
  elif defined(windows):
    if us >= 16_000:
      winSleep(uint32(us div 1000))
    else:
      var freq = 0'i64
      var start = 0'i64
      if winQueryPerformanceFrequency(addr freq) != 0 and freq > 0 and
          winQueryPerformanceCounter(addr start) != 0:
        let ticks = max(1'i64, (freq * int64(us)) div 1_000_000'i64)
        var now = start
        while now - start < ticks:
          discard winSwitchToThread()
          if winQueryPerformanceCounter(addr now) == 0:
            break
      else:
        discard winSwitchToThread()
  else:
    sleep(max(1, us div 1000))

proc osCoalesceYield*() {.inline, gcsafe.} =
  ## Brief (~150 us on POSIX and Windows via `nanosleep` / QPC+`SwitchToThread`)
  ## adaptive leader-handoff window used by multi-writer group commit ONLY when
  ## the immediately previous batch had >1 writers and the new leader currently
  ## sees only itself, letting just-woken peers rejoin the next batch instead of
  ## ping-ponging 1 / (N-1) — without incurring Windows's 15.625 ms `Sleep(1)` tick.
  osSleepUs(150)
