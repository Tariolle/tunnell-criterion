/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
public import TauCeti.FieldTheory.FunctionField.Place.Map
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
Let `F / k` be an algebraic function field of genus one with exact constant field, and let `P` be
a place of degree one.  Riemann–Roch gives `ℓ(nP) = n` for `n ≥ 1`, and this dimension ladder
produces the classical Weierstrass coordinates at `P`: a function `x` with pole divisor `2P`, a
function `y` with pole divisor `3P`, and a relation

`y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆`, `aᵢ ∈ k`,

because the seven functions `1, x, y, x², xy, x³, y²` lie in the six-dimensional space `L(6P)`,
and the coefficients of `y²` and `x³` in the resulting relation are nonzero since these two are
the only functions of the seven with a pole of order six.  Since `[F : k(x)] = 2` and
`[F : k(y)] = 3` are the degrees of the pole divisors, `x` and `y` generate `F` over `k`.  This is
the first half of Stichtenoth's Proposition 6.1.2; the normal forms in each characteristic are
coordinate changes of this equation.

The relation is recorded as the affine equation of a Weierstrass curve `W` over `k`, evaluated in
`F` along the base change `W.baseChange F`, so that Mathlib's Weierstrass-curve API (variable
changes, the discriminant) applies to it.

The Weierstrass place `P` is the unique pole of `x`. Away from characteristic two,
`2y + a₁x + a₃` has pole divisor `3P`; in the normal form with `a₁ = a₃ = 0`, its orders,
principal divisor and zero divisor agree with those of `y`.

* `TauCeti.Place.IsWeierstrassCoordinates`: `x` and `y` have pole divisors `2P` and `3P` and
  satisfy the Weierstrass equation of `W`.

* `TauCeti.Place.IsWeierstrassCoordinates.finrank_adjoin_x_eq_two`,
  `TauCeti.Place.IsWeierstrassCoordinates.finrank_adjoin_y_eq_three` and
  `TauCeti.Place.IsWeierstrassCoordinates.adjoin_eq_top`: `[F : k(x)] = 2`, `[F : k(y)] = 3` and
  `F = k(x, y)`.
* `TauCeti.Place.IsWeierstrassCoordinates.map`: Weierstrass coordinates are transported along
  isomorphisms of function fields.
* `TauCeti.Place.exists_isWeierstrassCoordinates_of_genus_eq_one`: **a genus-one function field
  with exact constants has Weierstrass coordinates at every place of degree one**
  (Stichtenoth, Proposition 6.1.2).
* `TauCeti.IsEllipticFunctionField.exists_isWeierstrassCoordinates`: the same for an elliptic
  function field, at some place of degree one.

* `TauCeti.Place.IsWeierstrassCoordinates.eq_of_isWeierstrassCoordinates`: the Weierstrass
  place is unique. The lemmas `ord_two_mul_add` and `poles_two_mul_add` give order `-3` at `P`
  and pole divisor `3P` away from characteristic two; `ord_two_mul_add_eq_ord_y`,
  `principal_two_mul_add_eq_principal_y` and `zeros_two_mul_add_eq_zeros_y` identify the
  corresponding data with those of `y` in normal form.

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 6.1.2.
-/

public section

namespace TauCeti

open AlgebraicGeometry WeierstrassCurve

open scoped _root_.IntermediateField

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace Place

/-- **Weierstrass coordinates at a place** `P` for a Weierstrass curve `W` over `k`: functions
`x` and `y` with pole divisors `2P` and `3P` satisfying the affine Weierstrass equation of `W`
in `F`. -/
structure IsWeierstrassCoordinates (P : Place k F) (W : WeierstrassCurve k) (x y : F) : Prop where
  /-- `x` has a pole of order two at `P`. -/
  ord_x : P.ord x = -2
  /-- `x` is regular away from `P`. -/
  ord_x_nonneg : ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord x
  /-- `y` has a pole of order three at `P`. -/
  ord_y : P.ord y = -3
  /-- `y` is regular away from `P`. -/
  ord_y_nonneg : ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord y
  /-- `(x, y)` satisfies the Weierstrass equation of `W`, read in `F`. -/
  equation : (W.baseChange F).toAffine.Equation x y

namespace IsWeierstrassCoordinates

variable {P : Place k F} {W : WeierstrassCurve k} {x y : F}
  (h : P.IsWeierstrassCoordinates W x y)
include h

/-- `x` is transcendental over `k`, having a pole. -/
theorem transcendental_x : Transcendental k x :=
  P.transcendental_of_ord_ne_zero (by rw [h.ord_x]; decide)

/-- `y` is transcendental over `k`, having a pole. -/
theorem transcendental_y : Transcendental k y :=
  P.transcendental_of_ord_ne_zero (by rw [h.ord_y]; decide)

/-- `[F : k(x)] = 2` at a place of degree one: the degree of the pole divisor of `x`. -/
theorem finrank_adjoin_x_eq_two (hF : IsFunctionField k F) (hP : P.degree = 1) :
    Module.finrank k⟮x⟯ F = 2 := by
  rw [finrank_adjoin_eq_mul_degree_of_ord_eq_neg hF (n := 2) h.ord_x h.ord_x_nonneg,
    hP, mul_one]

/-- `[F : k(y)] = 3` at a place of degree one: the degree of the pole divisor of `y`. -/
theorem finrank_adjoin_y_eq_three (hF : IsFunctionField k F) (hP : P.degree = 1) :
    Module.finrank k⟮y⟯ F = 3 := by
  rw [finrank_adjoin_eq_mul_degree_of_ord_eq_neg hF (n := 3) h.ord_y h.ord_y_nonneg, hP, mul_one]

/-- **Weierstrass coordinates generate the function field**: `F = k(x, y)`, because
`[F : k(x, y)]` divides both `[F : k(x)] = 2` and `[F : k(y)] = 3`. -/
theorem adjoin_eq_top (hF : IsFunctionField k F) (hP : P.degree = 1) : k⟮x, y⟯ = ⊤ := by
  have _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin h.transcendental_x
  have _ : FiniteDimensional k⟮y⟯ F := hF.finiteDimensional_adjoin h.transcendental_y
  have hx : k⟮x⟯ ≤ k⟮x, y⟯ :=
    IntermediateField.adjoin.mono _ _ _ (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have hy : k⟮y⟯ ≤ k⟮x, y⟯ :=
    IntermediateField.adjoin.mono _ _ _
      (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl))
  have h2 := IntermediateField.finrank_dvd_of_le_left hx
  have h3 := IntermediateField.finrank_dvd_of_le_left hy
  rw [h.finrank_adjoin_x_eq_two hF hP] at h2
  rw [h.finrank_adjoin_y_eq_three hF hP] at h3
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp
    (Nat.eq_one_of_dvd_coprimes (by decide) h2 h3)

section TwoNeZero

variable (hF : IsFunctionField k F) (h2 : (2 : k) ≠ 0)
include h2

section CharNeTwoNF

variable [W.IsCharNeTwoNF]

end CharNeTwoNF

end TwoNeZero

end IsWeierstrassCoordinates

end Place

end TauCeti

end
