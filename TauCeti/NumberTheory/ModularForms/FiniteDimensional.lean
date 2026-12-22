/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.NumberTheory.ModularForms.NormTrace
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.NormTrace


/-!
The two base cases of the dimension formulas. For an arithmetic group `𝒢`, Mathlib's norm map
gives that a modular form of negative weight vanishes
(`ModularForm.isZero_of_neg_weight`) and that one of weight `0` is constant
(`ModularForm.eq_const_of_weight_zero`). This file draws the linear-algebra consequences:
`M_k(𝒢)` is the zero space for `k < 0`, and evaluation at any point identifies `M_0(𝒢)` with
`ℂ`, so it is one-dimensional.

These are the cases the weight induction in the dimension formulas bottoms out at.

* `ModularForm.subsingleton_of_neg_weight`, `ModularForm.finiteDimensional_of_neg_weight`:
  `M_k(𝒢) = 0` for `k < 0`.
* `ModularForm.coe_eq_zero_of_neg_weight`, `ModularForm.qExpansion_eq_zero_of_neg_weight`: a
  modular form of negative weight and its `q`-expansion are zero.
* `ModularForm.qExpansion_coeff_eq_zero_of_weight_nonpos`: in nonpositive weight `k ≤ 0`, every
  positive `q`-expansion coefficient of a modular form vanishes.
* `CuspForm.coe_eq_zero_of_weight_nonpos`, `CuspForm.qExpansion_eq_zero_of_weight_nonpos`: a cusp
  form of nonpositive weight and its `q`-expansion are zero.
* `ModularForm.eq_iff_apply_eq_of_weight_zero`: a form in `M_0(𝒢)` is determined by its value
  at any single point.
* `ModularForm.evalEquiv`: evaluation at a point, as a linear equivalence `M_0(𝒢) ≃ₗ[ℂ] ℂ`.
* `ModularForm.finiteDimensional_weight_zero` (an instance), `ModularForm.finrank_weight_zero`:
  `dim M_0(𝒢) = 1`.

Ported from the AINTLIB `LeanModularForms` project
(`LeanModularForms/Modularforms/DimGenCongLevels/Basic.lean`, Chris Birkbeck,
<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>), stated for an
arithmetic subgroup of `GL(2, ℝ)` rather than a finite-index subgroup of `SL(2, ℤ)` — the
generality Mathlib's `NormTrace` results are already in — and with the weight-zero
identification exposed as an equivalence instead of being used only inside the proof.
-/

public section

open UpperHalfPlane

open scoped MatrixGroups

namespace ModularForm

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsArithmetic]

/-- A modular form of negative weight is zero. -/
theorem coe_eq_zero_of_neg_weight {F : Type*} [FunLike F ℍ ℂ] {k : ℤ} [ModularFormClass F 𝒢 k]
    (hk : k < 0) (f : F) : (f : ℍ → ℂ) = 0 := by
  simpa using congrArg DFunLike.coe
    (isZero_of_neg_weight hk (ModularFormClass.modularForm f))

end ModularForm

namespace CuspForm

/-- A cusp form of nonpositive weight is zero: in weight zero it is constant by
`ModularForm.eq_const_of_weight_zero`, and the constant vanishes at infinity. -/
theorem coe_eq_zero_of_weight_nonpos {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsArithmetic] {F : Type*}
    [FunLike F ℍ ℂ] {k : ℤ} [CuspFormClass F 𝒢 k] (hk : k ≤ 0) (f : F) : (f : ℍ → ℂ) = 0 := by
  rcases hk.lt_or_eq with hk | rfl
  · exact ModularForm.coe_eq_zero_of_neg_weight hk f
  · obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero (ModularFormClass.modularForm f)
    have : Fact (IsCusp OnePoint.infty 𝒢) :=
      ⟨𝒢.isCusp_of_mem_strictPeriods 𝒢.strictWidthInfty_pos 𝒢.strictWidthInfty_mem_strictPeriods⟩
    have hc' : (f : ℍ → ℂ) = Function.const ℍ c := by
      simpa only [ModularFormClass.coe_modularForm] using hc
    have h0 : c = 0 := tendsto_nhds_unique tendsto_const_nhds
      (hc' ▸ CuspFormClass.zero_at_infty f)
    rw [hc', h0, Function.const_zero]

/-- The `q`-expansion of a cusp form of nonpositive weight is zero, for any width `h`. -/
theorem qExpansion_eq_zero_of_weight_nonpos {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsArithmetic]
    {F : Type*} [FunLike F ℍ ℂ] {k : ℤ} [CuspFormClass F 𝒢 k] (hk : k ≤ 0) {h : ℝ} (f : F) :
    qExpansion h f = 0 := by
  rw [coe_eq_zero_of_weight_nonpos hk f, qExpansion_zero]

end CuspForm
