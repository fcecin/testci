## Helper module for cross-module private-field `object of RootObj` RTTI tests.
import results

type
  PrivRttiBase* = object of RootObj
    baseId: int

  PrivRttiChild* = object of PrivRttiBase
    childTag: string

  PrivOptRttiBase* = object of RootObj
    baseQty: Positive

  PrivOptRttiChild* = object of PrivOptRttiBase
    childNote: Opt[string]

  WrapPrivOptRtti* = object
    inner: PrivOptRttiChild

proc makePrivRttiChild*(id: int, tag: string): PrivRttiChild =
  PrivRttiChild(baseId: id, childTag: tag)

proc privRttiVals*(c: PrivRttiChild): (int, string) =
  (c.baseId, c.childTag)

proc makePrivOptRttiChild*(qty: Positive, note: Opt[string]): PrivOptRttiChild =
  PrivOptRttiChild(baseQty: qty, childNote: note)

proc privOptRttiVals*(c: PrivOptRttiChild): (Positive, Opt[string]) =
  (c.baseQty, c.childNote)

proc makeWrapPrivOptRtti*(qty: Positive, note: Opt[string]): WrapPrivOptRtti =
  WrapPrivOptRtti(inner: PrivOptRttiChild(baseQty: qty, childNote: note))

proc isPrivRttiChild*(b: var PrivRttiBase): bool =
  b of PrivRttiChild

proc isPrivOptRttiChild*(b: var PrivOptRttiBase): bool =
  b of PrivOptRttiChild

proc checkWrapPrivOptRtti*(w: var WrapPrivOptRtti): bool =
  isPrivOptRttiChild(w.inner)

method describePrivRtti*(b: PrivRttiBase): string {.base.} =
  "base"

method describePrivRtti*(b: PrivRttiChild): string =
  "child:" & b.childTag
