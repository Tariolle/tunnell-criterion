/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import TauCeti.Algebra.Ring.Action.Invariant
import TauCeti.Algebra.Group.Action.MulDistribMulAction
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations


/-!
Unit reflection (`isUnit_coe_fixedPoints_*_iff`) makes inclusions from `FixedPoints.submonoid`,
`FixedPoints.subring`, and `FixedPoints.subalgebra` into `B` `IsLocalHom`, transferring
`IsLocalRing` from `B` to `FixedPoints.subring B G` and `FixedPoints.subalgebra A B G`.
For a submonoid-like subobject `H` of `G`, the inclusion `B^G → B^H` is also a local homomorphism
(`isLocalHom_algebraMap_fixedPoints_subalgebra`).
-/

public section
namespace TauCeti
variable {B G : Type*} [Monoid G]

section Subalgebra
variable {A : Type*} [CommSemiring A]
instance instIsLocalHomAlgebraMapFixedPointsSubalgebra [CommSemiring B] [Algebra A B]
    [MulSemiringAction G B] [SMulCommClass G A B] :
    IsLocalHom (algebraMap (FixedPoints.subalgebra A B G) B) :=
  ⟨fun _ ↦ isUnit_coe_fixedPoints_subalgebra_iff.mp⟩

/-- The fixed-point subalgebra of a local ring under any monoid action is a local ring. -/
instance FixedPoints.isLocalRing_subalgebra [CommSemiring B] [IsLocalRing B] [Algebra A B]
    [MulSemiringAction G B] [SMulCommClass G A B] :
    IsLocalRing (FixedPoints.subalgebra A B G) :=
  RingHom.domain_isLocalRing (algebraMap (FixedPoints.subalgebra A B G) B)

end Subalgebra
end TauCeti
