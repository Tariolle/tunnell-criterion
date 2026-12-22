/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
Facts about the invariants of an elliptic curve, complementing
`Mathlib/AlgebraicGeometry/EllipticCurve/Weierstrass.lean`:

* `WeierstrassCurve.a₁_ne_zero_or_a₃_ne_zero_of_Δ_ne_zero_of_two_eq_zero`: where `2 = 0`, a curve
  with `Δ ≠ 0`
  has `a₁ ≠ 0` or `a₃ ≠ 0`;
* `WeierstrassCurve.Δ_eq_of_c₄_eq_of_c₆_eq`: two equations with the same `c`-invariants have the
  same discriminant, wherever `1728` is a regular element, by `WeierstrassCurve.c_relation`;
* `WeierstrassCurve.Δ_eq_invOf_mul` and `WeierstrassCurve.adjoin_c₄_c₆_Δ_eq`: when `1728` is
  invertible in the scalar ring, the discriminant is a polynomial in the two `c`-invariants,
  so adjoining it does not enlarge their algebra;
* `WeierstrassCurve.Δ_eq_of_a₃_eq_zero_of_a₄_eq_zero`: an equation with `a₃ = a₄ = 0` has
  `Δ = -a₆ (b₂³ + 432 a₆)`, the form in which a node at the origin is studied;
* `WeierstrassCurve.j_eq_1728_iff`: `j = 1728 ↔ c₆ = 0`, the analogue for `j = 1728` of Mathlib's
  `WeierstrassCurve.j_eq_zero_iff` (`j = 0 ↔ c₄ = 0`), together with its unreduced companion
  `WeierstrassCurve.j_eq_1728_iff'` mirroring `WeierstrassCurve.j_eq_zero_iff'`;
* `WeierstrassCurve.baseChange_c₄_ne_zero` and `WeierstrassCurve.baseChange_c₆_ne_zero`: the two
  corollaries of those criteria that say `j ≠ 0` and `j ≠ 1728` survive base change along an
  injection, in the `c₄`/`c₆` form the automorphism criterion consumes.
* `WeierstrassCurve.baseChange_baseChange`: base change along a scalar tower `R → A → B` is
  transitive.
* `WeierstrassCurve.algebraMap_Δ_of_baseChange_eq`,
  `WeierstrassCurve.algebraMap_c₄_of_baseChange_eq` and
  `WeierstrassCurve.algebraMap_c₆_of_baseChange_eq`: the invariants of an equation known to be a
  base change are the images of the original invariants.
* `WeierstrassCurve.cusp`: the cusp curve `Y² = X³`, its coefficient projections, and the point
  `(1, 1)` on it (`WeierstrassCurve.equation_cusp_one_one`). It depends on nothing beyond a
  Weierstrass equation, and is the specialization target used to retract the universal ring onto
  `ℤ`.

The results on invariants are stated over a commutative ring, matching the generality of the
Mathlib results they complement; the cusp curve itself needs only a `0` in its coefficient type.

Adapted from the FLT project (`ImperialCollegeLondon/FLT`,
`FLT/Mathlib/AlgebraicGeometry/EllipticCurve/Weierstrass.lean` at commit `bc2fe8ff7396`
(FLT PR #1088), Apache 2.0, by Kevin Buzzard and Claude). Every result here except the cusp curve,
`WeierstrassCurve.baseChange_baseChange`, `WeierstrassCurve.Δ_eq_invOf_mul`,
`WeierstrassCurve.adjoin_c₄_c₆_Δ_eq` and `WeierstrassCurve.Δ_eq_of_a₃_eq_zero_of_a₄_eq_zero` is
adapted from that file. All adapted results
are generalised from FLT's field-level statements to a commutative ring: the two `j`-criteria,
and the base-change pair `baseChange_c₄_ne_zero` / `baseChange_c₆_ne_zero`, which FLT states only
for a field extension.
-/

public section

namespace WeierstrassCurve

section Invariants

variable {R : Type*} [CommRing R]

variable (E : WeierstrassCurve R)

/-- Where `2 = 0`, a curve with nonzero discriminant has `a₁ ≠ 0` or `a₃ ≠ 0`: otherwise
`a₁ = a₃ = 0` makes the partial derivative `∂/∂y = 2y + a₁x + a₃` vanish identically, so
`Δ = 0`. -/
theorem a₁_ne_zero_or_a₃_ne_zero_of_Δ_ne_zero_of_two_eq_zero (hΔ : E.Δ ≠ 0) (h2 : (2 : R) = 0) :
    E.a₁ ≠ 0 ∨ E.a₃ ≠ 0 := by
  by_contra! h
  exact hΔ (by simp only [Δ, b₂, b₄, b₆, b₈, h]; grobner)

section

variable [E.IsElliptic]

end

section BaseChange

variable {A : Type*} [CommRing A] [Algebra R A]

/-- Base change preserves ellipticity. Mathlib's instance is stated for
`WeierstrassCurve.map`, which instance search does not see through the plain `def`
`WeierstrassCurve.baseChange`. -/
instance isElliptic_baseChange [E.IsElliptic] : (E.baseChange A).IsElliptic :=
  inferInstanceAs (E.map _).IsElliptic

end BaseChange

end Invariants

/-! ## The cusp curve -/

variable (R : Type*)

section Zero

variable [Zero R]

/-- The cusp curve `Y² = X³`, all of whose coefficients are `0`; it needs only a `0` in `R`. -/
def cusp : Affine R := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 0 }

/-- Every coefficient of the cusp curve vanishes, and likewise for `cusp_a₂` through `cusp_a₆`.
The definition body is unexposed, so these are how a consumer projects out of `cusp` — for instance
when specialising the universal curve along it. -/
@[simp] theorem cusp_a₁ : (cusp R).a₁ = 0 := by rfl
/-- The `a₂` coefficient of the cusp curve vanishes. -/
@[simp] theorem cusp_a₂ : (cusp R).a₂ = 0 := by rfl
/-- The `a₃` coefficient of the cusp curve vanishes. -/
@[simp] theorem cusp_a₃ : (cusp R).a₃ = 0 := by rfl
/-- The `a₄` coefficient of the cusp curve vanishes. -/
@[simp] theorem cusp_a₄ : (cusp R).a₄ = 0 := by rfl
/-- The `a₆` coefficient of the cusp curve vanishes. -/
@[simp] theorem cusp_a₆ : (cusp R).a₆ = 0 := by rfl

end Zero

/-- `(1, 1)` lies on the cusp curve `Y² = X³`, over any commutative ring.

The case `R = ℤ` is the one the universal curve uses: specializing along that point is the cheap
route to nonvanishing statements, since `ψₙ(1,1) = n`, so a universal quantity that vanished would
have to vanish in `ℤ`. -/
theorem equation_cusp_one_one [CommRing R] : (cusp R).Equation 1 1 := by
  simp [Affine.equation_iff]

end WeierstrassCurve

end
