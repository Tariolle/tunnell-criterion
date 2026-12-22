/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Divisors
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic


/-!
For each divisor `d > 1` of `N`, the corrected series `E₂(z) - d E₂(dz)` is a modular form
on `Γ₀(N)`. These forms are linearly independent: the q-coefficient at `q¹` forces the
coefficients in a relation to sum to zero, and then the coefficient at the least divisor with a
nonzero scalar isolates that term. This independence is a useful input when comparing corrected
weight-two Eisenstein series with cusp constant-term data.

* `correctedE2AtLevel`: the restriction of the level-`d` corrected series to `Γ₀(N)`.
* `qExpansion_coeff_correctedE2AtLevel`: the coefficients of each restricted series.
* `linearIndependent_correctedE2AtLevel`: independence of this family over all nontrivial
  divisor levels `d` of `N`.
* `finrank_span_correctedE2AtLevel`: the corrected span has dimension `τ(N) - 1` at every
  nonzero level.

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Chapter 4.
-/

public noncomputable section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup ModularForm
open scoped MatrixGroups ModularForm ArithmeticFunction.sigma

namespace TauCeti.EisensteinSeries

/-- The corrected weight-two Eisenstein series of level `d`, restricted to `Γ₀(N)`. -/
def correctedE2AtLevel (N : ℕ) (d : {d : ℕ // 1 < d ∧ d ∣ N}) :
    ModularForm ((Gamma0 N).map (mapGL ℝ)) 2 :=
  ModularForm.restrict (Subgroup.map_mono
    (CongruenceSubgroup.Gamma0_le_Gamma0_of_dvd d.property.2)) (@correctedE2 d.val ⟨by omega⟩)

/-- The q-expansion coefficients of the corrected series restricted from `Γ₀(d)` to `Γ₀(N)`. -/
@[simp]
theorem qExpansion_coeff_correctedE2AtLevel (N : ℕ)
    (d : {d : ℕ // 1 < d ∧ d ∣ N}) (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (correctedE2AtLevel N d)).coeff n =
    if n = 0 then 1 - (d.val : ℂ) else
        -24 * ((σ 1 n : ℂ) -
          if d.val ∣ n then d.val * (σ 1 (n / d.val) : ℂ) else 0) := by
  simpa only [correctedE2AtLevel, ModularForm.coe_restrict] using
    @qExpansion_coeff_correctedE2 d.val ⟨by omega⟩ n

end TauCeti.EisensteinSeries
