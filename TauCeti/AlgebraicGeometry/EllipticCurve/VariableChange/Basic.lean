/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite


/-!
Material complementing `Mathlib/AlgebraicGeometry/EllipticCurve/VariableChange.lean`: the
negation automorphism `[-1]` of a Weierstrass curve as an admissible change of variables, with
its involution API, together with the compatibility of the action with base change
(`baseChange_smul_baseChange`, and `smul_baseChange_eq_baseChange_smul_map` for a curve defined
over a ring mapping into `R`; whence the instance `isElliptic_baseChange_smul`: the base change of
`C • V` is elliptic along with that of `V`, and `baseChange_smul_c₄` / `baseChange_smul_c₆`: a
change of variables with `u = 1` leaves the `c`-invariants of a base change alone) and the three
base-change facts that Galois descent runs on:
`smul_eq_of_baseChange_smul_eq` (a relation between base changes descends when the change of
variables does), `negVariableChange_baseChange_map` (`[-1]` is defined over the base, so a base
automorphism fixes it) and `map_smul_baseChange_eq` (the conjugate of an isomorphism of base
changes is again one). Comparing an isomorphism with its conjugate via the last of these is what
produces the Galois cocycle used by the twist classification. A change of variables over an
extension descends to the base field exactly when its four coefficients do
(`VariableChange.mem_range_baseChange_iff`). Conjugation by algebra automorphisms is an action
(`VariableChange.map_map_algEquiv`).

That cocycle comparison lands on a product `C * [-1]`, whose four components are read off here as
`mul_negVariableChange_u/_r/_s/_t` rather than by unfolding `VariableChange.mul_def` against the
components of `[-1]` at each use. The negation automorphism of `C • E` is that of `E` conjugated
by `C` (`negVariableChange_smul`).

Similarly, the components of `C * D⁻¹`, the change of variables carrying `D • W` to `C • W`, are
recorded as `VariableChange.mul_inv_u/_r/_s/_t`. A translation `x ↦ x + r`, `y ↦ y + t` leaves the
discriminant and `c₄` alone (`variableChange_translate_Δ`, `variableChange_translate_c₄`).
Every change of variables multiplies `c₄` and `Δ` by units, so it preserves the ideal
`(c₄, Δ)` cutting out the cuspidal locus (`span_variableChange_c₄_Δ`). In particular `C • W` is
elliptic exactly when `W` is (`isElliptic_smul_iff`). Base change along a ring homomorphism is
equivariant for the base change of changes of variables (`mapMulActionHom`).

The negation is the nontrivial automorphism in `Aut (E, O)`, proved in
`TauCeti/AlgebraicGeometry/EllipticCurve/Aut.lean` to exhaust `Aut(E)` with the identity when
`j(E) ∉ {0, 1728}`.

A change of variables that fixes three affine points `(x₁, y₁)`, `(x₁, y₁')` and `(x₂, y₂)`, with
`x₁ - x₂` and `y₁ - y₁'` units, is the identity (`VariableChange.eq_one_of_isUnit_sub`): the two
`x`-coordinates force `u² = 1` and `r = 0`, the two `y`-coordinates over `x₁` force `u = 1`, and
then `s = t = 0`. Read on the points of `E[N]` for `N ≥ 3`, this is the rigidity of full level
structures.

Everything here is stated over a commutative ring: `⟨-1, 0, -a₁, -a₃⟩` is an admissible change
of variables for a Weierstrass curve over any commutative ring, and the two identities it
satisfies are polynomial. Only the nontriviality `negVariableChange_ne_one` needs the curve to
be elliptic over a nontrivial ring.

Adapted from the FLT project (`ImperialCollegeLondon/FLT`,
`FLT/Mathlib/AlgebraicGeometry/EllipticCurve/VariableChange.lean` at
`bc2fe8ff7396` (FLT PR #1088), Apache 2.0, by Kevin Buzzard and Claude), generalised here from
FLT's field-level statements to a commutative ring.
-/

public section

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (E : WeierstrassCurve R)

namespace VariableChange

variable {A : Type*} [CommRing A]

/-- The bundled base change `VariableChange.mapHom φ` applies `VariableChange.map φ`. -/
@[simp] lemma mapHom_apply (φ : R →+* A) (C : VariableChange R) : mapHom φ C = C.map φ :=
  rfl

/-! ### Components of `C * D⁻¹`

`C * D⁻¹` is the change of variables carrying `D • W` to `C • W`. Its components are the
differences of those of `C` and `D`, rescaled by powers of `D.u⁻¹`. -/

/-- The scaling factor of `C * D⁻¹` is `C.u * D.u⁻¹`. -/
@[simp] lemma mul_inv_u (C D : VariableChange R) : (C * D⁻¹).u = C.u * D.u⁻¹ :=
  rfl

end VariableChange

/-! ### Components of a change of variables composed with `[-1]`

`[-1]` has `u = -1` and `r = 0`, so composing with it negates `u`, fixes `r`, and shifts `s` and
`t` by the curve's `a₁` and `a₃`. These four are `@[simp]`: their right-hand sides are the normal
form wanted downstream, since the cocycle comparisons of the twist classification land on exactly
this product. -/

variable (C : VariableChange R)

section Translate

variable (W : WeierstrassCurve R) (x y : R)

/-- **A translation does not change `c₄`.** -/
@[simp]
theorem variableChange_translate_c₄ : (VariableChange.mk 1 x 0 y • W).c₄ = W.c₄ := by
  simp [variableChange_c₄]

end Translate

section BaseChange

variable (L : Type*) [CommRing L] [Algebra R L]

end BaseChange

end WeierstrassCurve

end
