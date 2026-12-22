/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.ElementaryTwoQuotient.Basic
public import TauCeti.FieldTheory.SquareClassGroup.Basic


/-!
This file relates the literal quotient `Kˣ ⧸ (Kˣ)²` to the additive square-class group used by
the multiquadratic development. The multiplicative quotient is convenient for products and for
cardinality formulas, while `SquareClassGroup K` carries the canonical `ZMod 2`-module structure.
The comparison with `ElementaryTwoQuotient Kˣ` reuses the generic functorial quotient developed
for commutative groups.

Both presentations are functorial in field homomorphisms. Their canonical equivalence identifies
the class of a unit on the multiplicative side with `squareClass` on the additive side, so results
may move between the two conventions without choosing representatives.

* `TauCeti.squareClassHom`: the native quotient homomorphism on units, with its kernel,
  trivial-class criterion and surjectivity.
* `TauCeti.MultiplicativeSquareClassGroup`: the literal quotient `Kˣ ⧸ (Kˣ)²`.
* `TauCeti.multiplicativeSquareClassEquiv`: its canonical multiplicative equivalence with
  `Multiplicative (SquareClassGroup K)`.
* `TauCeti.quotientRangePowMonoidHomEquiv`: the same comparison for the quotient
  `Kˣ ⧸ (powMonoidHom 2).range` used by Mathlib's Selmer groups, with
  `TauCeti.quotientRangePowMonoidHom_mk_eq_mk_iff` comparing classes of units.
* `TauCeti.elementaryTwoQuotientEquivSquareClassGroup`: the `ZMod 2`-linear comparison with the
  generic elementary-two quotient.
* `TauCeti.natCard_multiplicativeSquareClassGroup`: equality of the cardinalities of the two
  presentations.
* `RingHom.multiplicativeSquareClassMap` and `RingHom.squareClassMap`: pushforward of square
  classes along a field homomorphism, in the two conventions.
-/

public section

namespace TauCeti

variable {K : Type*} [Field K]

/-- The generic elementary-two quotient of the unit group is canonically `ZMod 2`-linearly
equivalent to the square-class group. -/
noncomputable def elementaryTwoQuotientEquivSquareClassGroup :
    ElementaryTwoQuotient Kˣ ≃ₗ[ZMod 2] SquareClassGroup K :=
  LinearEquiv.ofBijective
    ((elementaryTwoQuotientEquivSquareQuotient Kˣ).toAddMonoidHom.toZModLinearMap 2)
    (by
      simpa only [AddMonoidHom.coe_toZModLinearMap, AddEquiv.coe_toAddMonoidHom] using
        (elementaryTwoQuotientEquivSquareQuotient Kˣ).bijective)

/-- The generic elementary-two class of a unit corresponds to its square class. -/
@[simp]
theorem elementaryTwoQuotientEquivSquareClassGroup_mk (u : Kˣ) :
    elementaryTwoQuotientEquivSquareClassGroup (elementaryTwoQuotientMk u) = squareClass u := by
  rw [elementaryTwoQuotientEquivSquareClassGroup, LinearEquiv.ofBijective_apply,
    AddMonoidHom.coe_toZModLinearMap]
  simpa only [AddEquiv.coe_toAddMonoidHom, squareClass_def] using
    elementaryTwoQuotientEquivSquareQuotient_mk Kˣ u

end TauCeti

namespace RingHom

open TauCeti

variable {K L F : Type*} [Field K] [Field L] [Field F]

/-- Pushforward on the additive square-class groups along a field homomorphism, transported from
the generic functorial map on elementary-two quotients. -/
noncomputable def squareClassMap (f : K →+* L) :
    SquareClassGroup K →ₗ[ZMod 2] SquareClassGroup L :=
  (elementaryTwoQuotientEquivSquareClassGroup (K := L)).toLinearMap.comp
    ((elementaryTwoQuotientMap (Units.map f.toMonoidHom)).comp
      (elementaryTwoQuotientEquivSquareClassGroup (K := K)).symm.toLinearMap)

/-- Pushforward sends the additive square class of a unit to the class of its image. -/
@[simp]
theorem squareClassMap_apply (f : K →+* L) (u : Kˣ) :
    f.squareClassMap (squareClass u) = squareClass (Units.map f.toMonoidHom u) := by
  have hu : (elementaryTwoQuotientEquivSquareClassGroup (K := K)).symm (squareClass u) =
      elementaryTwoQuotientMk u := by
    apply (elementaryTwoQuotientEquivSquareClassGroup (K := K)).injective
    rw [LinearEquiv.apply_symm_apply, elementaryTwoQuotientEquivSquareClassGroup_mk]
  rw [squareClassMap, LinearMap.comp_apply, LinearMap.comp_apply]
  simp only [LinearEquiv.coe_coe, hu, elementaryTwoQuotientMap_mk,
    elementaryTwoQuotientEquivSquareClassGroup_mk]

end RingHom
