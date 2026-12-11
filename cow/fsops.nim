## Low-level OS durability & locking primitives shared by `cow/volume` and
## `cow/segments` (`cow/fsops.nim`).
##
## Closes all classic POSIX/Windows crash-physics holes:
## * Exclusive non-blocking directory locking (`flock(LOCK_EX | LOCK_NB)` on
##   POSIX; exclusive `CreateFileW` on Windows) prevents accidental dual-writer
##   corruption across processes (and within a process via distinct open FDs).
## * `syncFileHandle` propagates `fsync`/`_commit` errors (retrying `EINTR`)
##   instead of silently discarding `EIO` / `ENOSPC`.
## * `fsyncDir` persists directory metadata (`rename`, `unlink`, file creation)
##   so ext4/XFS/APFS cannot roll back an atomic rename after power loss.
## * `truncateFileInPlace` shrinks torn tails via `ftruncate` without zeroing
##   the intact prefix.

{.push raises: [].}

import std/os
import results
import ./types

when defined(posix):
  import std/posix
elif defined(windows):
  import std/widestrs

when defined(posix):
  const
    LockEx = 2.cint
    LockNb = 4.cint
    LockUn = 8.cint

  proc cFlock(fd: cint, operation: cint): cint {.importc: "flock", header: "<sys/file.h>".}
  proc cRename(oldname, newname: cstring): cint {.importc: "rename", header: "<stdio.h>".}
  proc cFtruncate(fd: cint, length: Off): cint {.importc: "ftruncate", header: "<unistd.h>".}
elif defined(windows):
  type WinHandle = pointer
  const
    InvalidHandleValue = cast[WinHandle](-1)
    GenericRead = 0x80000000'u32
    GenericWrite = 0x40000000'u32
    OpenAlways = 4'u32
    FileAttributeNormal = 0x80'u32
    MoveFileReplaceExisting = 0x1'u32
    MoveFileWriteThrough = 0x8'u32

  proc cCommit(fd: cint): cint {.importc: "_commit", header: "<io.h>".}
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
  proc winMoveFileExW(
      lpExistingFileName, lpNewFileName: WideCString, dwFlags: uint32
  ): int32 {.importc: "MoveFileExW", stdcall, dynlib: "kernel32".}

type
  DirLock* = object
    active*: bool
    when defined(posix):
      fd: cint
    elif defined(windows):
      handle: WinHandle

proc fsyncFd*(fd: cint): Result[void, CowError] =
  when defined(posix):
    while true:
      let rc = posix.fsync(fd)
      if rc == 0:
        return ok()
      let e = errno
      if e == EINTR:
        continue
      return err(cowErr(cowIo, "fsync failed (errno=" & $e & ")"))
  elif defined(windows):
    if cCommit(fd) != 0:
      return err(cowErr(cowIo, "_commit failed"))
    ok()
  else:
    ok()

proc syncFileHandle*(f: File): Result[void, CowError] =
  try:
    f.flushFile()
  except CatchableError as e:
    return err(cowErr(cowIo, "flushFile failed: " & e.msg))
  fsyncFd(cint(f.getFileHandle()))

proc fsyncDir*(dir: string): Result[void, CowError] =
  ## Persists directory entry mutations (`rename`, `unlink`, new files) on POSIX.
  if dir.len == 0:
    return ok()
  when defined(posix):
    let fd = posix.open(dir.cstring, O_RDONLY)
    if fd < 0:
      let e = errno
      if e == EINVAL or e == EACCES:
        return ok()
      return err(cowErr(cowIo, "cannot open directory `" & dir & "` for fsync (errno=" & $e & ")"))
    defer:
      discard posix.close(fd)
    while true:
      let rc = posix.fsync(fd)
      if rc == 0:
        return ok()
      let e = errno
      if e == EINTR:
        continue
      # Some virtual filesystems (e.g. tmpfs/FUSE/some NFS) return EINVAL/EROFS/EBADF for dir fsync.
      if e == EINVAL or e == EROFS or e == EBADF:
        return ok()
      return err(cowErr(cowIo, "fsync on directory `" & dir & "` failed (errno=" & $e & ")"))
  else:
    ok()

proc acquireDirLock*(dir: string): Result[DirLock, CowError] =
  ## Acquires an exclusive non-blocking OS lock on `<dir>/.lock`.
  if dir.len == 0:
    return ok(DirLock(active: false))
  let lockPath = dir / ".lock"
  when defined(posix):
    let fd = posix.open(lockPath.cstring, O_CREAT or O_RDWR, Mode(0o644))
    if fd < 0:
      return err(cowErr(cowIo, "cannot open lock file `" & lockPath & "` (errno=" & $errno & ")"))
    while true:
      let rc = cFlock(fd, LockEx or LockNb)
      if rc == 0:
        return ok(DirLock(active: true, fd: fd))
      let e = errno
      if e == EINTR:
        continue
      discard posix.close(fd)
      if e == EWOULDBLOCK or e == EAGAIN:
        return err(cowErr(cowAlreadyLocked, "directory is already locked by another handle/process: `" & dir & "`"))
      return err(cowErr(cowIo, "flock failed on `" & lockPath & "` (errno=" & $e & ")"))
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
      return err(cowErr(cowAlreadyLocked, "directory is already locked by another handle/process: `" & dir & "`"))
    ok(DirLock(active: true, handle: h))
  else:
    ok(DirLock(active: false))

proc releaseDirLock*(dl: var DirLock) =
  if not dl.active:
    return
  dl.active = false
  when defined(posix):
    if dl.fd >= 0:
      discard cFlock(dl.fd, LockUn)
      discard posix.close(dl.fd)
      dl.fd = -1
  elif defined(windows):
    if dl.handle != nil and dl.handle != InvalidHandleValue:
      discard winCloseHandle(dl.handle)
      dl.handle = nil

proc readAllBytes*(path: string): Result[seq[byte], CowError] =
  try:
    if not fileExists(path):
      return ok(newSeq[byte]())
    let f = open(path, fmRead)
    defer: f.close()
    let sz = int(f.getFileSize())
    var buf = newSeq[byte](sz)
    if sz > 0:
      let got = f.readBuffer(addr buf[0], sz)
      buf.setLen(got)
    ok(buf)
  except CatchableError as e:
    err(cowErr(cowIo, "cannot read `" & path & "`: " & e.msg))

proc writeAllBytes*(path: string, data: openArray[byte], sync: bool): Result[void, CowError] =
  try:
    let f = open(path, fmWrite)
    defer: f.close()
    if data.len > 0:
      let written = f.writeBuffer(unsafeAddr data[0], data.len)
      if written != data.len:
        return err(cowErr(cowIo, "short write to `" & path & "`"))
    if sync:
      let sr = syncFileHandle(f)
      if sr.isErr:
        return err(cowErr(cowIo, "sync failed on `" & path & "`: " & $sr.error))
    else:
      f.flushFile()
    ok()
  except CatchableError as e:
    err(cowErr(cowIo, "cannot write `" & path & "`: " & e.msg))

proc atomicWriteFile*(
    tmpPath, finalPath: string, data: openArray[byte], sync: bool
): Result[void, CowError] =
  let w = writeAllBytes(tmpPath, data, sync = sync)
  if w.isErr:
    return w
  when defined(windows):
    let wTmp = newWideCString(tmpPath)
    let wDst = newWideCString(finalPath)
    if winMoveFileExW(wTmp, wDst, MoveFileReplaceExisting or MoveFileWriteThrough) == 0:
      return err(cowErr(cowIo, "cannot atomically replace `" & finalPath & "` from `" & tmpPath & "`"))
    ok()
  else:
    if cRename(tmpPath.cstring, finalPath.cstring) != 0:
      return err(cowErr(cowIo, "cannot atomically rename `" & tmpPath & "` to `" & finalPath & "` (errno=" & $errno & ")"))
    if sync:
      return fsyncDir(parentDir(finalPath))
    ok()

proc truncateFileInPlace*(
    path: string, validBytes: int64, sync = true
): Result[void, CowError] =
  ## Shrinks `path` to `validBytes` in place via `ftruncate` (never zeroes the
  ## intact prefix `0 ..< validBytes`).
  when defined(posix):
    let fd = posix.open(path.cstring, O_RDWR)
    if fd < 0:
      return err(cowErr(cowCorrupt, "cannot open `" & path & "` for truncate (errno=" & $errno & ")"))
    defer:
      discard posix.close(fd)
    while true:
      let rc = cFtruncate(fd, Off(validBytes))
      if rc == 0:
        break
      let e = errno
      if e == EINTR:
        continue
      return err(cowErr(cowCorrupt, "ftruncate failed on `" & path & "` (errno=" & $e & ")"))
    if sync:
      let sr = fsyncFd(fd)
      if sr.isErr:
        return err(cowErr(cowCorrupt, "fsync after ftruncate failed on `" & path & "`: " & $sr.error))
    ok()
  else:
    # Non-POSIX fallback: atomic write of intact prefix to `.tmp` + replace.
    let allRes = readAllBytes(path)
    if allRes.isErr:
      return err(allRes.error)
    var buf = allRes.value
    if validBytes < int64(buf.len):
      buf.setLen(int(validBytes))
    atomicWriteFile(path & ".trunc.tmp", path, buf, sync = sync)

proc unlinkFileSafe*(path: string, syncDir = false): Result[void, CowError] =
  try:
    if fileExists(path):
      removeFile(path)
      if syncDir:
        return fsyncDir(parentDir(path))
    ok()
  except CatchableError as e:
    err(cowErr(cowIo, "cannot remove `" & path & "`: " & e.msg))
