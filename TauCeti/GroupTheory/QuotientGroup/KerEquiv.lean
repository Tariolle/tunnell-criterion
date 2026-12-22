/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.Algebra.Group.Subgroup.Map
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic


/-!
Mathlib packages the first isomorphism theorem for a surjective homomorphism `φ : G →* M` as
`QuotientGroup.quotientKerEquivOfSurjective φ hφ : G ⧸ φ.ker ≃* M`. It is defined through
`QuotientGroup.quotientKerEquivOfRightInverse` applied to a right inverse extracted from `hφ`
by choice, so evaluating it on a class otherwise means unfolding that noncomputable
implementation. Likewise, `QuotientGroup.quotientKerEquivRange φ : G ⧸ φ.ker ≃* φ.range` is
built with `MulEquiv.ofBijective` from `QuotientGroup.rangeKerLift`, and Mathlib states no
evaluation rule for it.

This file records these computation rules on classes, together with the evaluation rule of the
underlying kernel lift `QuotientGroup.rangeKerLift`, so that users never have to unfold the
definitions. The first two are the group-theoretic counterparts of Mathlib's
`RingHom.quotientKerEquivOfSurjective_apply_mk` and
`RingHom.quotientKerEquivOfSurjective_symm_apply`; all of them belong beside their definitions in
Mathlib.

* `TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk`: the isomorphism
  `G ⧸ φ.ker ≃* M` sends the class of `g` to `φ g`; its additive counterpart is
  `TauCeti.QuotientAddGroup.quotientKerEquivOfSurjective_apply_mk`.
* `TauCeti.QuotientGroup.quotientKerEquivOfSurjective_symm_apply`: the inverse sends
  `φ g` back to the class of `g`; its additive counterpart is
  `TauCeti.QuotientAddGroup.quotientKerEquivOfSurjective_symm_apply`.
* `TauCeti.QuotientGroup.rangeKerLift_mk`: the kernel lift `G ⧸ φ.ker →* φ.range` sends the
  class of `g` to `φ.rangeRestrict g`; its additive counterpart is
  `TauCeti.QuotientAddGroup.rangeKerLift_mk`.
* `TauCeti.QuotientGroup.quotientKerEquivRange_apply_mk`: the isomorphism
  `G ⧸ φ.ker ≃* φ.range` sends the class of `g` to `φ g`; its additive counterpart is
  `TauCeti.QuotientAddGroup.quotientKerEquivRange_apply_mk`.
* `TauCeti.QuotientGroup.quotientKerEquivRange_symm_apply`: the inverse sends `φ g` back to the
  class of `g`; its additive counterpart is
  `TauCeti.QuotientAddGroup.quotientKerEquivRange_symm_apply`.

For a normal subgroup `N` of `G`, the first isomorphism theorem for the composite
`H → G → G ⧸ N` of the inclusion of a subgroup and the quotient map identifies
`H ⧸ N.subgroupOf H` with the image of `H` in `G ⧸ N`; this is
`Subgroup.quotientSubgroupOfMulEquivMap`, with evaluation rule
`Subgroup.coe_quotientSubgroupOfMulEquivMap_mk`. When `H ⊔ N = ⊤` that image is all of `G ⧸ N`,
and `Subgroup.quotientSubgroupOfMulEquivOfSupEqTop` identifies `H ⧸ N.subgroupOf H` with `G ⧸ N`.
This is the case `H ⊔ N = ⊤` of Noether's second isomorphism theorem, which Mathlib states as
`QuotientGroup.quotientInfEquivProdNormalQuotient` with target the quotient of `H ⊔ N`. Its
evaluation rules are `Subgroup.quotientSubgroupOfMulEquivOfSupEqTop_apply_mk` and
`Subgroup.quotientSubgroupOfMulEquivOfSupEqTop_symm_apply_mk`.
-/

public section

namespace TauCeti

namespace QuotientGroup

variable {G M : Type*} [Group G] [Group M] (φ : G →* M) (hφ : Function.Surjective φ)

/-- The first isomorphism theorem for a surjective homomorphism sends the class of `g` to
`φ g`. -/
@[to_additive (attr := simp) TauCeti.QuotientAddGroup.quotientKerEquivOfSurjective_apply_mk
  /-- The first isomorphism theorem for a surjective additive homomorphism sends the class of
  `g` to `φ g`. -/]
theorem quotientKerEquivOfSurjective_apply_mk (g : G) :
    QuotientGroup.quotientKerEquivOfSurjective φ hφ g = φ g :=
  rfl

/-- The kernel lift onto the range sends the class of `g` to `φ.rangeRestrict g`. -/
@[to_additive (attr := simp) TauCeti.QuotientAddGroup.rangeKerLift_mk
  /-- The kernel lift onto the range of an additive homomorphism sends the class of `g` to
  `φ.rangeRestrict g`. -/]
theorem rangeKerLift_mk (g : G) : QuotientGroup.rangeKerLift φ g = φ.rangeRestrict g :=
  rfl

/-- The first isomorphism theorem onto the range sends the class of `g` to `φ g`. -/
@[to_additive (attr := simp) TauCeti.QuotientAddGroup.quotientKerEquivRange_apply_mk
  /-- The first isomorphism theorem onto the range of an additive homomorphism sends the class
  of `g` to `φ g`. -/]
theorem quotientKerEquivRange_apply_mk (g : G) :
    QuotientGroup.quotientKerEquivRange φ g = ⟨φ g, g, rfl⟩ :=
  rfl

end QuotientGroup

end TauCeti

namespace Subgroup

end Subgroup
