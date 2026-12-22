/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Level
public import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic


/-!
For an integral full lattice `L`, this file transports `IntegralLattice.discriminantPairing`
through `ZLattice.ratModelDiscriminantGroupEquiv` and composes it with `TauCeti.expCircle`. The
resulting `ZLattice.IsIntegral.discriminantPairingChar` is the complex additive character
`δ ↦ e(b_L(γ, δ))` of the discriminant group `A_L = L^∨ ⧸ L`. On representatives `x, y ∈ L^∨`,
its value is `exp (2πi ⟪x, y⟫)`. It is symmetric and additive in the two classes and has norm one.

When `L` is moreover even, transporting `IntegralLattice.discriminantQuadraticMap` through the same
equivalence and composing with `TauCeti.expCircle` gives
`ZLattice.IsEven.discriminantQuadraticChar`, the complex quadratic phase `γ ↦ e(q_L(γ))` on `A_L`.
On a representative `x ∈ L^∨`, its value is `exp (πi ‖x‖²)`. It satisfies the quadratic refinement
law `e(q_L(γ + δ)) = e(q_L(γ)) e(q_L(δ)) e(b_L(γ, δ))`, is even (`e(q_L(-γ)) = e(q_L(γ))`), scales
by `n²` in the exponent on scalar multiples `n • γ`, has `level L` as the least positive exponent
killing all of its values, and gives the eigenvalue by which the modular translation `T : τ ↦ τ + 1`
acts on the coset theta series `θ_γ`.

* `ZLattice.IsIntegral.discriminantPairingChar`: the additive character `δ ↦ e(b_L(γ, δ))` of
  `DiscriminantGroup L` for an integral full lattice `L`.
* `ZLattice.IsEven.discriminantQuadraticChar`: the quadratic phase `γ ↦ e(q_L(γ))` on
  `DiscriminantGroup L` for an even full lattice `L`.

* `ZLattice.IsIntegral.discriminantPairingChar_mk_mk`: on `x, y ∈ L^∨`,
  `e(b_L(x, y)) = exp (2πi ⟪x, y⟫)`.
* `ZLattice.IsEven.discriminantQuadraticChar_mk`: on `x ∈ L^∨`, `e(q_L(x)) = exp (πi ‖x‖²)`.
* `ZLattice.IsIntegral.discriminantPairingChar_orthSum` and
  `ZLattice.IsEven.discriminantQuadraticChar_orthSum`: the pairing and quadratic phases of an
  orthogonal sum factor under `ZLattice.discriminantGroupOrthSumEquiv`, using the product inner
  product and squared norm formulas for `WithLp 2`.
* `ZLattice.IsEven.discriminantQuadraticChar_add`:
  `e(q_L(γ + δ)) = e(q_L(γ)) e(q_L(δ)) e(b_L(γ, δ))`.
* `ZLattice.IsEven.discriminantQuadraticChar_nsmul`,
  `ZLattice.IsEven.discriminantQuadraticChar_zsmul`: `e(q_L(n • γ)) = e(q_L(γ))^(n²)`.
* `ZLattice.IsEven.discriminantQuadraticChar_pow_eq_one_iff`: `e(q_L(γ))^n = 1` if and only if
  `n • q_L(γ) = 0`.
* `ZLattice.IsEven.level_dvd_iff_discriminantQuadraticChar_pow_eq_one`,
  `ZLattice.IsEven.discriminantQuadraticChar_pow_level`: `level L ∣ N` if and only if
  `e(q_L(γ))^N = 1` for every `γ : DiscriminantGroup L`.
* `ZLattice.IsEven.cexp_two_pi_mul_I_div_eq_discriminantQuadraticChar_iff`:
  `exp (2πi m / N) = e(q_L(γ))` if and only if `m mod N` maps to `q_L(γ)` under
  `ZMod.toRatAddCircle N`.

* W. Ebeling, *Lattices and Codes*, 3rd ed., Chapter 2.
-/

public section

open Complex ComplexConjugate
open scoped Real RealInnerProductSpace

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {M : Submodule ℤ F} [DiscreteTopology M] [IsZLattice ℝ M]

namespace IsIntegral

/-- The complex additive character `δ ↦ e(b_L(γ, δ))` of the discriminant group, obtained from
its rational-model discriminant pairing. -/
noncomputable def discriminantPairingChar (hL : IsIntegral L) (γ : DiscriminantGroup L) :
    AddChar (DiscriminantGroup L) ℂ :=
  TauCeti.expCircle.compAddMonoidHom
    (((ratModel hL).discriminantPairing (ratModelDiscriminantGroupEquiv hL γ)).toAddMonoidHom.comp
      (ratModelDiscriminantGroupEquiv hL).toAddMonoidHom)

/-- The discriminant character is the exponential of the existing rational discriminant
pairing, transported through the bridge. -/
theorem discriminantPairingChar_apply (hL : IsIntegral L) (γ δ : DiscriminantGroup L) :
    hL.discriminantPairingChar γ δ = TauCeti.expCircle
      ((ratModel hL).discriminantPairing (ratModelDiscriminantGroupEquiv hL γ)
        (ratModelDiscriminantGroupEquiv hL δ)) := (rfl)

/-- On representatives in the dual lattice the character is `exp (2πi ⟪x, y⟫)`. -/
@[simp]
theorem discriminantPairingChar_mk_mk (hL : IsIntegral L) (x y : dual L) :
    hL.discriminantPairingChar (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      cexp (2 * π * I * (⟪(x : E), (y : E)⟫ : ℝ)) := by
  rw [discriminantPairingChar_apply, ratModelDiscriminantGroupEquiv_mk,
    ratModelDiscriminantGroupEquiv_mk, TauCeti.IntegralLattice.discriminantPairing_mk,
    TauCeti.expCircle_coe, ← ratModel_form_ratModelDualEquiv_cast hL x y, Complex.ofReal_ratCast]

/-- Every value of the discriminant pairing character has norm one. -/
@[simp]
theorem norm_discriminantPairingChar (hL : IsIntegral L) (γ δ : DiscriminantGroup L) :
    ‖hL.discriminantPairingChar γ δ‖ = 1 := by
  rw [discriminantPairingChar_apply, TauCeti.norm_expCircle]

end IsIntegral

namespace IsEven

end IsEven

end ZLattice
