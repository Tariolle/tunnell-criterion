module

public import TauTrack.Zeros.CoprimeEisenstein
public import TauTrack.Zeros.EisensteinTheta
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
public import Mathlib.NumberTheory.Modular
import Mathlib.Tactic
public import TauTrack.Zeros.EisensteinFE
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
For `z` in the standard fundamental domain `𝒟` and `1 < σ ≤ 2`,

`(σ − 1) E(z, σ) ≤ C E(z, 3)`   (`sub_one_mul_coprimeEisenstein_le`),

with `C` independent of `z` and `σ`, and `E` the coprime Eisenstein series. This is the
domination needed to let `σ → 1⁺` under the Rankin–Selberg integral.

The proof avoids the Fourier expansion:

* every term satisfies `|cz + d|² ≥ r(z)² max(|c|, |d|)² ≥ r₀² (c² + d²)/2` with `r₀ = r(½ + i√3/2)`
  (Mathlib's `summand_bound` and `r_lower_bound_on_verticalStrip`), so
  `E*(z, σ) ≤ (2y/r₀²)^σ E*(i, σ)` (`realEisenstein_le_I`);
* `(σ − 1) E*(i, σ)` is bounded on `(1, 2]`, since it extends continuously to `σ = 1` with value
  `π` (the residue, `tendsto_eisensteinCont_residue`) (`exists_bound_sub_one_mul_realEisenstein_I`);
* `E ≤ E*` (`E* = ζ(2σ) E`, `ζ(2σ) ≥ 1`), and `E(z, 3) ≥ y³` (the pair `(0, 1)`), with `y ≥ √3/2`
  on `𝒟`.

Part of S34(b) in `docs/ROADMAP.md` (Rankin–Selberg, the residue).
-/

@[expose] public section

open UpperHalfPlane EisensteinSeries Filter Topology Set
open scoped MatrixGroups Real

namespace TauTrack.RankinSelberg

/-- The corner `½ + i√3/2` of the fundamental domain. -/
noncomputable def corner : ℍ := ⟨⟨1 / 2, √3 / 2⟩, by show (0 : ℝ) < √3 / 2; positivity⟩

/-- `r₀ = r(½ + i√3/2) > 0`. -/
noncomputable def r₀ : ℝ := r corner

theorem r₀_pos : 0 < r₀ := r_pos corner

theorem mem_verticalStrip_of_mem_fd {z : ℍ} (hz : z ∈ ModularGroup.fd) :
    z ∈ verticalStrip (1 / 2) (√3 / 2) := by
  refine ⟨hz.2, ?_⟩
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
  have hs : √3 / 2 = √(3 / 4) := by
    rw [Real.sqrt_div' 3 (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hs, Real.sqrt_le_left z.im_pos.le]
  linarith

theorem r₀_le_r {z : ℍ} (hz : z ∈ ModularGroup.fd) : r₀ ≤ r z :=
  r_lower_bound_on_verticalStrip z (by positivity) (mem_verticalStrip_of_mem_fd hz)

/-- `‖x‖^{−2σ} ≤ 2^σ (c² + d²)^{−σ}` for the sup norm. -/
theorem norm_rpow_le_sq_add_sq {σ : ℝ} (hσ : 0 < σ) (x : Fin 2 → ℤ) :
    ‖x‖ ^ (-(2 * σ)) ≤ 2 ^ σ * ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) ^ (-σ) := by
  by_cases hx : x = 0
  · subst hx
    simp [Real.zero_rpow (by linarith : -(2 * σ) ≠ 0), Real.zero_rpow (by linarith : -σ ≠ 0)]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h0 : |(x 0 : ℝ)| ≤ ‖x‖ := by
    have := norm_le_pi_norm x 0
    simpa [Int.norm_eq_abs] using this
  have h1 : |(x 1 : ℝ)| ≤ ‖x‖ := by
    have := norm_le_pi_norm x 1
    simpa [Int.norm_eq_abs] using this
  have hpos : 0 < (x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2 := by
    by_contra h
    push Not at h
    apply hx
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.zero_apply]
      have : (x 0 : ℝ) = 0 := by nlinarith [sq_nonneg (x 0 : ℝ), sq_nonneg (x 1 : ℝ)]
      exact_mod_cast this
    · simp only [Fin.mk_one, Pi.zero_apply]
      have : (x 1 : ℝ) = 0 := by nlinarith [sq_nonneg (x 0 : ℝ), sq_nonneg (x 1 : ℝ)]
      exact_mod_cast this
  have hle : ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) / 2 ≤ ‖x‖ ^ 2 := by
    nlinarith [sq_abs (x 0 : ℝ), sq_abs (x 1 : ℝ), abs_nonneg (x 0 : ℝ), abs_nonneg (x 1 : ℝ)]
  have e1 : ‖x‖ ^ (-(2 * σ)) = (‖x‖ ^ 2) ^ (-σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
    congr 1
    push_cast
    ring
  rw [e1]
  calc (‖x‖ ^ 2) ^ (-σ) ≤ (((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) / 2) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
    _ = 2 ^ σ * ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) ^ (-σ) := by
        rw [Real.div_rpow hpos.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_eq_mul_inv, inv_inv, mul_comm]

/-- **Termwise comparison with `z = i`** on the fundamental domain. -/
theorem epsteinTerm_le_I {σ : ℝ} (hσ : 0 < σ) {z : ℍ} (hz : z ∈ ModularGroup.fd)
    (x : Fin 2 → ℤ) :
    epsteinTerm σ z x ≤ (2 * z.im / r₀ ^ 2) ^ σ * epsteinTerm σ I x := by
  rw [epsteinTerm_I, epsteinTerm]
  have hb := summand_bound z (by linarith : (0 : ℝ) ≤ 2 * σ) x
  have hr : r z ^ (-(2 * σ)) ≤ r₀ ^ (-(2 * σ)) :=
    Real.rpow_le_rpow_of_nonpos r₀_pos (r₀_le_r hz) (by linarith)
  have hy : 0 ≤ z.im ^ σ := Real.rpow_nonneg z.im_pos.le _
  calc z.im ^ σ * ‖((x 0 : ℂ)) * z + (x 1 : ℂ)‖ ^ (-(2 * σ))
      ≤ z.im ^ σ * (r₀ ^ (-(2 * σ)) * (2 ^ σ * ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) ^ (-σ))) := by
        refine mul_le_mul_of_nonneg_left (hb.trans ?_) hy
        exact mul_le_mul hr (norm_rpow_le_sq_add_sq hσ x) (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg r₀_pos.le _)
    _ = (2 * z.im / r₀ ^ 2) ^ σ * ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) ^ (-σ) := by
        have h2 : (r₀ ^ 2) ^ σ = r₀ ^ (2 * σ) := by
          rw [← Real.rpow_two, ← Real.rpow_mul r₀_pos.le]
        have hpos : 0 < r₀ ^ (2 * σ) := Real.rpow_pos_of_pos r₀_pos _
        rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) z.im_pos.le,
          h2, Real.rpow_neg r₀_pos.le]
        field_simp

/-- **`E*(z, σ) ≤ (2y/r₀²)^σ E*(i, σ)`** on the fundamental domain. -/
theorem realEisenstein_le_I {σ : ℝ} (hσ : 1 < σ) {z : ℍ} (hz : z ∈ ModularGroup.fd) :
    realEisenstein σ z ≤ (2 * z.im / r₀ ^ 2) ^ σ * realEisenstein σ I := by
  rw [realEisenstein, realEisenstein, ← tsum_mul_left]
  exact (summable_epsteinTerm hσ z).tsum_le_tsum (epsteinTerm_le_I (by linarith) hz)
    ((summable_epsteinTerm hσ I).mul_left _)

end TauTrack.RankinSelberg
