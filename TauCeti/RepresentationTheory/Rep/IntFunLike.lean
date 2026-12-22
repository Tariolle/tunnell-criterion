module

public import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Intertwining maps of integral representations as functions

Port-only file. At Mathlib d13f23b7, instance resolution finds `AddCommGroup.toIntModule` before
`Rep.hV2` for an object of `Rep ℤ G`, so the `ConcreteCategory` instance of `Rep ℤ G` cannot
synthesize its `FunLike` argument. This instance provides it with the module structure of `Rep`.
-/

@[expose] public section

universe w

attribute [local instance 2000] Rep.hV2 in
/-- Intertwining maps between integral representations are functions. -/
instance Rep.instFunLikeIntertwiningMapInt {G : Type*} [Monoid G] (X Y : Rep.{w} ℤ G) :
    FunLike (X.ρ.IntertwiningMap Y.ρ) X Y :=
  inferInstance
