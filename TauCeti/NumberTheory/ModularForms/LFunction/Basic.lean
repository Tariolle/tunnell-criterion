/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.LSeries.Injectivity
public import Mathlib.NumberTheory.ModularForms.LFunction
public import TauCeti.NumberTheory.LSeries.EntireExtension
import TauCeti.NumberTheory.ModularForms.FiniteDimensional
import TauCeti.NumberTheory.LSeries.MeanSquare
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.LFunction


/-!
Mathlib's `Mathlib/NumberTheory/ModularForms/LFunction.lean` defines the completed
L-function `ModularForm.Λ` and the L-function `ModularForm.L` of a modular form for an
arithmetic level, with the Dirichlet-series identities `ModularForm.hasSum_L` and
`CuspForm.hasSum_L` on their convergence half-planes, and — for cusp forms — entire
continuation (`CuspForm.differentiable_L`). This file supplies the interface between that
API and Mathlib's `LSeries` of the `q`-expansion coefficients:

* abscissa-of-absolute-convergence bounds for the coefficient series, and
* the identification of `LSeries` of the coefficients with `ModularForm.L` on the
  convergence half-plane, in both the modular and the cuspidal ranges.

* `ModularForm.abscissaOfAbsConv_qExpansion_coeff_eq_bot_of_weight_nonpos`: in weight `k ≤ 0`,
  all positive `q`-expansion coefficients vanish
  (`ModularForm.qExpansion_coeff_eq_zero_of_weight_nonpos`), so the abscissa of absolute
  convergence is `⊥`.
* `ModularForm.abscissaOfAbsConv_qExpansion_coeff_le`: for a modular form of weight
  `k`, the abscissa of absolute convergence of the coefficient series is at most
  `k + 1` (from `aₙ = O(nᵏ)`), with `ModularForm.LSeriesSummable_qExpansion_coeff` giving
  absolute convergence on `Re s > k + 1`.
* `CuspForm.abscissaOfAbsConv_qExpansion_coeff_le`: for a cusp form, at most `(k+1)/2`
  (from Mathlib's mean-square coefficient bound and Cauchy–Schwarz). In weight one this
  gives the bound `1`, which the pointwise estimate `aₙ = O(n^{k/2})` does not give.
  `CuspForm.LSeriesSummable_qExpansion_coeff` is the resulting absolute convergence on
  `Re s > (k+1)/2`.
* `ModularForm.LSeries_qExpansion_coeff_eq`, `CuspForm.LSeries_qExpansion_coeff_eq`:
  on the respective half-planes, `LSeries` of the coefficients is
  `(Γ.strictWidthInfty : ℂ) ^ (-s) * L hk f s` for Mathlib's `ModularForm.L`.
* `ModularForm.Λ_natCast_add_one`: `Λ(f, n + 1) = n! / (2π)ⁿ⁺¹ · L(f, n + 1)` at the positive
  integers, so that there `Λ` and `L` vanish together (`ModularForm.Λ_natCast_add_one_eq_zero_iff`).
* `CuspForm.hasEntireExtension_qExpansion_coeff`: the coefficient series of a cusp form
  has an entire extension.
* `CuspForm.L_ne_zero_of_qExpansion_coeff_ne_zero`: a nonzero coefficient makes
  the entire L-function nonzero.
* `CuspForm.eq_strictWidthInfty_cpow_mul_L`: uniqueness of the width-normalized entire
  continuation.

The non-cuspidal abscissa bound `k + 1` is weaker than Diamond–Shurman Prop. 5.9.1
(which gives convergence for `Re s > k`). On any level containing `Γ₁(N)`,
`TauCeti.ModularFormClass.abscissaOfAbsConv_qExpansion_coeff_le_of_Gamma1_le` sharpens it to `k`
in all weights (for the period-`1` `q`-expansion), via `aₙ = O(n^{k-1})` in weight `k ≥ 3`,
`aₙ = O(n^{1+ε})` in weight two, and the weight-one cusp–Eisenstein decomposition combined with
the cuspidal mean-square bound in weight one. The entire continuation of the cusp-form series is
`CuspForm.hasEntireExtension_qExpansion_coeff` below.

Ported from the AINTLIB `LeanModularForms` project
(`LeanModularForms/Modularforms/LFunction.lean`), rebuilt to consume Mathlib's
`ModularForm.L` rather than defining a parallel Dirichlet series.
The sharper cuspidal abscissa uses Mathlib's
`CuspFormClass.sum_range_norm_sq_qExpansion_coeff_isBigO`, followed by Cauchy–Schwarz
and Abel summation through `TauCeti.LSeries.abscissaOfAbsConv_le_of_sum_norm_sq_bigO`.

* [DS] Diamond–Shurman, *A First Course in Modular Forms*, §5.9
* [Miy] Miyake, *Modular Forms*, Thm 4.5.16
* The AINTLIB `LeanModularForms` project,
  <https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>
  (`Modularforms/LFunction.lean`)
-/

public section

noncomputable section

open Filter LSeries UpperHalfPlane

variable {k : ℤ} {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
variable {F : Type*} [FunLike F ℍ ℂ] {s : ℂ}

/-- The `HasSum`-to-`LSeries` boundary shared by the identification theorems below:
plain Dirichlet sums at `s ≠ 0` converging to `v` identify `LSeries a s` with `v`. -/
private lemma LSeries_eq_of_hasSum {a : ℕ → ℂ} {v : ℂ} (hs0 : s ≠ 0)
    (h : HasSum (fun n : ℕ ↦ a n / (n : ℂ) ^ s) v) : LSeries a s = v := by
  rw [← funext (LSeries.term_of_ne_zero' hs0 a)] at h
  exact LSeriesHasSum.LSeries_eq h

namespace ModularForm

end ModularForm

namespace CuspForm

/-- **The mean-square abscissa bound for cusp forms**: the Dirichlet series of the
`q`-expansion coefficients converges absolutely for `Re s > (k+1)/2`. In particular its
abscissa is at most one in weight one. -/
theorem abscissaOfAbsConv_qExpansion_coeff_le [CuspFormClass F Γ k] (f : F) :
    abscissaOfAbsConv (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) ≤
      ((((k : ℝ) + 1) / 2 : ℝ) : EReal) := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    have hO : (fun n ↦ ∑ j ∈ Finset.Icc 1 n,
        ‖(qExpansion Γ.strictWidthInfty f).coeff j‖ ^ 2) =O[atTop]
        fun n ↦ (n : ℝ) ^ (k : ℝ) :=
      TauCeti.isBigO_sum_Icc_of_sum_range (fun _ ↦ sq_nonneg _)
        (by simpa only [Real.rpow_natCast] using
          CuspFormClass.sum_range_norm_sq_qExpansion_coeff_isBigO f)
    simpa only [Int.cast_natCast] using
      TauCeti.LSeries.abscissaOfAbsConv_le_of_sum_norm_sq_bigO hO
        (le_trans (by norm_num) (Nat.cast_nonneg k))
  · refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y _ ↦ ?_
    rw [qExpansion_eq_zero_of_weight_nonpos (le_of_lt (lt_of_not_ge hk)) f]
    simp only [map_zero]
    exact LSeriesSummable_zero

/-- The Dirichlet series of the `q`-expansion coefficients of a cusp form converges absolutely
on the half-plane `Re s > (k+1)/2`. -/
theorem LSeriesSummable_qExpansion_coeff [CuspFormClass F Γ k] (f : F)
    (hs : ((k : ℝ) + 1) / 2 < s.re) :
    LSeriesSummable (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) s :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re
    ((abscissaOfAbsConv_qExpansion_coeff_le f).trans_lt (mod_cast hs))

/-- On the half-plane `Re s > k/2 + 1`, the Dirichlet series of the `q`-expansion
coefficients of a cusp form is Mathlib's `ModularForm.L`, up to the width factor.
Not `@[simp]`: as with the modular-form version, `hk` occurs in the right-hand side. -/
theorem LSeries_qExpansion_coeff_eq (hk : 0 < k) [CuspFormClass F Γ k] (f : F)
    (hs : k / 2 + 1 < s.re) :
    LSeries (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) s =
      (Γ.strictWidthInfty : ℂ) ^ (-s) * ModularForm.L hk f s := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp only [Complex.zero_re] at hs
    have hk' : (0 : ℝ) < (k : ℝ) := mod_cast hk
    linarith
  exact LSeries_eq_of_hasSum hs0 (hasSum_L hk f hs)

/-- **Entire continuation of the L-series of a cusp form**: the Dirichlet series of the
`q`-expansion coefficients of a cusp form has an entire extension, namely
`s ↦ (Γ.strictWidthInfty : ℂ) ^ (-s) * L hk f s` in positive weight (in nonpositive weight the
form is zero). -/
theorem hasEntireExtension_qExpansion_coeff [CuspFormClass F Γ k] (f : F) :
    LSeries.HasEntireExtension (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) := by
  rcases lt_or_ge 0 k with hk | hk
  · refine LSeries.HasEntireExtension.of_extension_of_eq_on_lt_re (c := (k : ℝ) / 2 + 1)
      ?_ ?_ (fun {s} hs ↦ (LSeries_qExpansion_coeff_eq hk f hs).symm)
    · refine (abscissaOfAbsConv_qExpansion_coeff_le f).trans_lt ?_
      exact EReal.coe_lt_top _
    · exact (Differentiable.const_cpow differentiable_neg
        (Or.inl (Complex.ofReal_ne_zero.mpr Γ.strictWidthInfty_pos.ne'))).mul
        (differentiable_L hk f)
  · refine LSeries.hasEntireExtension_of_support_finite ?_
    rw [qExpansion_eq_zero_of_weight_nonpos hk f]
    simp

end CuspForm
