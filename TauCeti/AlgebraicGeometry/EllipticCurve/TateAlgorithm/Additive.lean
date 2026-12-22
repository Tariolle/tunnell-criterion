/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.FieldTheory.Perfect
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.LocalPolynomial
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Let `R` be a discrete valuation ring with uniformiser `ϖ` and perfect residue field `k`. Once
Step 2 of Tate's algorithm has moved the singular point of the reduction to the origin
(`WeierstrassCurve.exists_map_residue_variableChange_isSingular_zero`), the reduction is additive
exactly when `ϖ ∣ b₂`, and the algorithm then runs three divisibility tests:

* Step 3: if `ϖ² ∤ a₆`, the reduction symbol is `II`;
* Step 4: if `ϖ³ ∤ b₈`, it is `III`;
* Step 5: if `ϖ³ ∤ b₆`, it is `IV`.

If all three fail, Step 6 changes coordinates over `R` so that

  `ϖ ∣ a₁`, `ϖ ∣ a₂`, `ϖ² ∣ a₃`, `ϖ² ∣ a₄`, `ϖ³ ∣ a₆`,

which is the normal form from which the cubic `T³ + (a₂/ϖ) T² + (a₄/ϖ²) T + a₆/ϖ³` of Steps 6–8 is
read. This file proves that Step 6 succeeds, with a change of variables `y ↦ y + s x + t` fixing
`x`. Each of its two halves completes a square modulo `ϖ`: first `T² + a₁ T − a₂`, whose
discriminant is `b₂`, then `T² + (a₃/ϖ) T − a₆/ϖ²`, whose discriminant is `b₆/ϖ²`. A quadratic with
vanishing discriminant over the perfect field `k` has a double root in `k`, which lifts to `R`
(`TauCeti.IsLocalRing.exists_add_two_mul_mem_maximalIdeal_and_sub_mul_sub_sq_mem_maximalIdeal`);
in characteristic `2` this is a square root, which is where perfectness enters. The conditions on
`a₃` and `a₄` that Step 2 provides are not needed as hypotheses: `ϖ ∣ a₃` follows from
`b₆ = a₃² + 4 a₆`, and `ϖ² ∣ a₄` in the normal form from `b₈ ≡ −a₄² (mod ϖ³)`.

The algorithm stops at Step 11 when `ϖⁱ ∣ aᵢ` for every `i`. The substitution `x ↦ ϖ² x`,
`y ↦ ϖ³ y` then divides each `aᵢ` by `ϖⁱ` and the discriminant by `ϖ¹²`, so the equation was not
minimal; `WeierstrassCurve.not_isMinimal_baseChange_of_pow_dvd` records this. Conversely, every
non-minimal equation is carried to this form by a translation over `R`
(`WeierstrassCurve.exists_variableChange_pow_dvd_a₁_a₂_a₃_a₄_a₆_of_not_isMinimal`): a change of
variables to an integral model of smaller discriminant has `ϖ ∣ u`, and its translation part is
integral. So an equation with nonzero discriminant is minimal exactly when no translation over `R`
brings it to the form of Step 11.

* `WeierstrassCurve.exists_variableChange_dvd_a₁_a₂_a₃_a₄_a₆`: **Step 6 of Tate's algorithm**.
  If `ϖ ∣ b₂`, `ϖ² ∣ a₆`, `ϖ³ ∣ b₆` and `ϖ³ ∣ b₈`, a change of variables `y ↦ y + s x + t` over `R`
  produces `ϖ ∣ a₁, a₂`, `ϖ² ∣ a₃, a₄` and `ϖ³ ∣ a₆`.
* `WeierstrassCurve.not_isMinimal_baseChange_of_pow_dvd`: **Step 11 of Tate's algorithm**. An
  equation over `R` with nonzero discriminant and `ϖⁱ ∣ aᵢ` for `i = 1, 2, 3, 4, 6` is not minimal
  over the fraction field.
* `WeierstrassCurve.exists_variableChange_pow_dvd_a₁_a₂_a₃_a₄_a₆_of_not_isMinimal` and
  `WeierstrassCurve.isMinimal_baseChange_iff_forall_not_pow_dvd_a₁_a₂_a₃_a₄_a₆`: conversely, a
  non-minimal equation is carried to the form of Step 11 by a change of variables over `R`.

* `WeierstrassCurve.pow_three_dvd_Δ_of_dvd_b₂_of_dvd_a₃_of_dvd_a₄_of_sq_dvd_a₆`,
  `WeierstrassCurve.pow_four_dvd_Δ_of_dvd_b₂_of_sq_dvd_b₆_of_pow_three_dvd_b₈`, and
  `WeierstrassCurve.pow_five_dvd_Δ_of_dvd_b₂_of_pow_three_dvd_b₆_of_pow_three_dvd_b₈`:
  discriminant bounds at the early additive tests;
  `WeierstrassCurve.sq_dvd_b₄_of_dvd_b₂_of_sq_dvd_b₆_of_pow_three_dvd_b₈` supplies the Step 4 bound.

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, IV.9,
  Steps 3 to 6 and Step 11 of Tate's algorithm.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, GTM 106, VII.1.3.
* J. Tate, *Algorithm for determining the type of a singular fibre in an elliptic pencil*, in
  *Modular Functions of One Variable IV*, LNM 476 (1975), 33–52.
-/

public section

namespace WeierstrassCurve

open IsLocalRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R}

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum in
/-- **The converse of Step 11 of Tate's algorithm.** If the base change of a Weierstrass equation
over `R` to the fraction field `K` is not minimal over `R`, then a translation `x ↦ x + r`,
`y ↦ y + s x + t` with `r`, `s`, `t ∈ R` carries it to an equation with `ϖ ∣ a₁`, `ϖ² ∣ a₂`,
`ϖ³ ∣ a₃`, `ϖ⁴ ∣ a₄` and `ϖ⁶ ∣ a₆`. -/
theorem exists_variableChange_pow_dvd_a₁_a₂_a₃_a₄_a₆_of_not_isMinimal (hϖ : Irreducible ϖ)
    (W : WeierstrassCurve R) (h : ¬ IsMinimal R (W.baseChange K)) :
    ∃ r s t : R, ϖ ∣ (VariableChange.mk 1 r s t • W).a₁ ∧
      ϖ ^ 2 ∣ (VariableChange.mk 1 r s t • W).a₂ ∧ ϖ ^ 3 ∣ (VariableChange.mk 1 r s t • W).a₃ ∧
      ϖ ^ 4 ∣ (VariableChange.mk 1 r s t • W).a₄ ∧ ϖ ^ 6 ∣ (VariableChange.mk 1 r s t • W).a₆ := by
  have : IsIntegral R (W.baseChange K) := ⟨⟨W, rfl⟩⟩
  -- Non-minimality provides an integral model `D • W` whose discriminant has larger valuation.
  obtain ⟨D, hD, hlt⟩ : ∃ D : VariableChange K, IsIntegral R (D • W.baseChange K) ∧
      valuation K (maximalIdeal R) (W.baseChange K).Δ <
        valuation K (maximalIdeal R) (D • W.baseChange K).Δ := by
    by_contra! hD
    refine h ⟨⟨by simpa using ‹IsIntegral R (W.baseChange K)›, fun C hC _ ↦ ?_⟩⟩
    have : IsIntegral R (C • W.baseChange K) := hC
    simp only [one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral]
    exact hD C hC
  -- So `v (u⁻¹) > 1`, and `u` is the image of an element `u₀` of `R` divisible by `ϖ`.
  rw [variableChange_Δ, map_mul, map_pow] at hlt
  have hu : 1 < valuation K (maximalIdeal R) ↑D.u⁻¹ := by
    by_contra! hu
    exact (mul_le_of_le_one_left' (pow_le_one' hu 12)).not_gt hlt
  obtain ⟨u₀, hu₀⟩ : IsLocalization.IsInteger R (D.u : K) := by
    refine (ValuationRing.isInteger_or_isInteger R (D.u : K)).resolve_right fun ⟨w, hw⟩ ↦ ?_
    rw [Units.val_inv_eq_inv_val, ← hw] at hu
    exact (valuation_le_one _ w).not_gt hu
  have hϖu : ϖ ∣ u₀ := by
    rw [← hϖ.valuation_algebraMap_lt_one_iff_dvd (K := K), hu₀]
    rw [Units.val_inv_eq_inv_val, map_inv₀] at hu
    simpa using inv_lt_one_of_one_lt₀ hu
  -- The translation part of `D` is integral, and `W` translated by it has the coefficients
  -- `u₀ⁱ aᵢ'`, where `aᵢ'` are those of the integral model `D • W`.
  obtain ⟨⟨r₀, hr⟩, ⟨s₀, hs⟩, ⟨t₀, ht⟩⟩ :=
    VariableChange.isInteger_r_s_t_of_smul_eq R (W₁ := W.baseChange K) D rfl u₀ hu₀
  have : IsIntegral R (D • W.baseChange K) := hD
  set W' := (D • W.baseChange K).integralModel R
  have hW' : W'.baseChange K = D • W.baseChange K := baseChange_integralModel_eq R _
  have key (i : ℕ) (x y : R) (hxy : algebraMap R K x = algebraMap R K u₀ ^ i * algebraMap R K y) :
      ϖ ^ i ∣ x := by
    rw [← map_pow, ← map_mul] at hxy
    rw [IsFractionRing.injective R K hxy]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hϖu i) _
  have e₁ : algebraMap R K W'.a₁ = (D • W.baseChange K).a₁ := by rw [← hW', baseChange, map_a₁]
  have e₂ : algebraMap R K W'.a₂ = (D • W.baseChange K).a₂ := by rw [← hW', baseChange, map_a₂]
  have e₃ : algebraMap R K W'.a₃ = (D • W.baseChange K).a₃ := by rw [← hW', baseChange, map_a₃]
  have e₄ : algebraMap R K W'.a₄ = (D • W.baseChange K).a₄ := by rw [← hW', baseChange, map_a₄]
  have e₆ : algebraMap R K W'.a₆ = (D • W.baseChange K).a₆ := by rw [← hW', baseChange, map_a₆]
  refine ⟨r₀, s₀, t₀, pow_one ϖ ▸ key 1 _ W'.a₁ ?_, key 2 _ W'.a₂ ?_, key 3 _ W'.a₃ ?_,
    key 4 _ W'.a₄ ?_, key 6 _ W'.a₆ ?_⟩
  all_goals
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, e₁, e₂, e₃, e₄, e₆, baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      hu₀, hr, hs, ht, map_add, map_sub, map_mul, map_pow, map_ofNat, inv_one, Units.val_one,
      one_mul, one_pow, Units.val_inv_eq_inv_val]
    field_simp

end WeierstrassCurve

namespace TauCeti

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (ϖ : R)

end TauCeti

end
