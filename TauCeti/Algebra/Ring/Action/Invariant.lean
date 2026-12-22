/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.Ring.Action.Subobjects
public import Mathlib.Algebra.Ring.Action.Invariant
import TauCeti.Algebra.Group.Action.MulDistribMulAction
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps


/-!
An invariant subring for a monoid action remains invariant after restricting the action to a
submonoid, or to any other submonoid-like subobject such as a subgroup. This instance lets
constructions such as ramification groups be applied directly to a subgroup of the acting group.

We also record the canonical equivalences between fixed-point subobjects
(`TauCeti.fixedPointsSubmonoidEquivSubsemiring`, `TauCeti.fixedPointsSubsemiringEquivSubring`,
`TauCeti.fixedPointsSubsemiringEquivSubalgebra`, `TauCeti.fixedPointsSubringEquivSubalgebra`),
that inclusions from `FixedPoints.subring B G` and `FixedPoints.subalgebra A B G` into `B` reflect
and preserve units (`TauCeti.isUnit_coe_fixedPoints_subring_iff`,
`TauCeti.isUnit_coe_fixedPoints_subalgebra_iff`) and divisibility under left-cancellative
multiplication (`TauCeti.coe_dvd_coe_fixedPoints_subsemiring_iff`,
`TauCeti.coe_dvd_coe_fixedPoints_subring_iff`, `TauCeti.coe_dvd_coe_fixedPoints_subalgebra_iff`),
and the tower infrastructure `B^G ≤ B^H` (`TauCeti.fixedPoints_subalgebra_le`,
`TauCeti.fixedPointsSubalgebraAlgebra`, `TauCeti.coe_algebraMap_fixedPoints_subalgebra`,
`TauCeti.isScalarTower_fixedPoints_subalgebra`, `TauCeti.faithfulSMul_fixedPoints_subalgebra`).
-/

public section

namespace Submonoid

variable {M R : Type*} [Monoid M] [Ring R] [MulSemiringAction M R]
variable {S : Type*} [SetLike S M] [SubmonoidClass S M] (s : S)
variable (U : Subring R) [IsInvariantSubring M U]

end Submonoid

namespace TauCeti

section FixedPointsEquiv

/-- The canonical multiplicative equivalence
`FixedPoints.submonoid G B ≃* FixedPoints.subsemiring B G`. -/
def fixedPointsSubmonoidEquivSubsemiring (B G : Type*) [Semiring B] [Monoid G]
    [MulSemiringAction G B] : FixedPoints.submonoid G B ≃* FixedPoints.subsemiring B G :=
  MulEquiv.refl _

/-- The canonical ring isomorphism
`FixedPoints.subsemiring B G ≃+* FixedPoints.subalgebra A B G`. -/
def fixedPointsSubsemiringEquivSubalgebra (A B G : Type*) [CommSemiring A] [Semiring B]
    [Algebra A B] [Monoid G] [MulSemiringAction G B] [SMulCommClass G A B] :
    FixedPoints.subsemiring B G ≃+* FixedPoints.subalgebra A B G :=
  RingEquiv.refl _

variable (A B G : Type*) [CommSemiring A] [Ring B] [Algebra A B] [Monoid G]
  [MulSemiringAction G B] [SMulCommClass G A B]

end FixedPointsEquiv

/-- Inclusion `FixedPoints.subalgebra A B G →ₐ[A] B` reflects and preserves units. -/
@[simp]
theorem isUnit_coe_fixedPoints_subalgebra_iff {A B G : Type*} [CommSemiring A] [Semiring B]
    [Algebra A B] [Monoid G] [MulSemiringAction G B] [SMulCommClass G A B]
    {x : FixedPoints.subalgebra A B G} : IsUnit (x : B) ↔ IsUnit x :=
  let e := (fixedPointsSubmonoidEquivSubsemiring B G).trans
    (fixedPointsSubsemiringEquivSubalgebra A B G).toMulEquiv
  (isUnit_coe_fixedPoints_submonoid_iff (x := e.symm x)).trans (MulEquiv.isUnit_map e.symm)

section FixedPointsDvd

variable {B G : Type*} [Monoid G]

end FixedPointsDvd

section FixedPointsTower

end FixedPointsTower

end TauCeti
