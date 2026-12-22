module

public import TauTrack.RankinSelberg.EisensteinBound
public import TauTrack.RankinSelberg.StripLIntegral
public import TauTrack.Zeros.EisensteinTheta
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic
public import TauTrack.Zeros.EisensteinFE
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
Let `F : ℍ → ℝ` be continuous and nonnegative with finite moments `∫_𝒟 F y^σ dμ` for `σ > 2`
(`IsKernel`). With `Θ_z(t) = ∑_{(c, d)} e^{−πt|cz + d|²/y}` the theta function of S27 and
`P = ∫_𝒟 F dμ`, the function

`Φ(t) = ∫_𝒟 F(z) (Θ_z(t) − 1) dμ`

satisfies `Φ(1/t) = tΦ(t) + (t − 1)P` and decays faster than any power of `t`. So `Φ + P` is a pair
for Mathlib's abstract functional equation (`kernelFEPair`; weight `1`, root number `1`, constant
terms `P`), and its completed function `Λ_F` is meromorphic with `Λ_F(1 − s) = Λ_F(s)` and simple
poles at `0`, `1` only, with residues `∓P`. For real `σ > 1`

`Λ_F(σ) = π^{−σ} Γ(σ) ζ(2σ) ∫_𝒟 F(z) E(z, σ) dμ`   (`kernelΛ_ofReal`),

with `E(z, σ) = ∑_{gcd(c, d) = 1} y^σ/|cz + d|^{2σ}`; in particular that integral is finite
(`lintegral_coprimeEisenstein_ne_top`). Invariance of `F` is not needed here; it is what turns
`∫_𝒟 F E(z, σ)` into a strip integral by unfolding (`Unfolding.lean`).

The level-one instance `F = |f|²yᵏ` is `Continuation.lean`; the level-`N` instance is the trace of
`|f|²yᵏ` over the cosets of `Γ` (`Trace.lean`).

Part of S34(b) in `docs/ROADMAP.md` (Rankin–Selberg).
-/

@[expose] public section

open Complex MeasureTheory Set ModularGroup Filter Topology EisensteinSeries Asymptotics
open UpperHalfPlane hiding I
open scoped ENNReal MatrixGroups ModularForm Real

namespace TauTrack.RankinSelberg

/-! ## Theta on the fundamental domain -/
/-! ## The theta function on the fundamental domain -/

/-- `Θ_z(1) − 1 ≤ (2/π²) E*(z, 2)`. -/
theorem epsteinTheta_one_sub_one_le (z : ℍ) :
    epsteinTheta z 1 - 1 ≤ 2 / π ^ 2 * realEisenstein 2 z := by
  have h1 := hasSum_epsteinTheta_sub_one z one_pos
  have h2 := (hasSum_realEisenstein (by norm_num : (1 : ℝ) < 2) z).mul_left (2 / π ^ 2)
  refine hasSum_le (fun x ↦ ?_) h1 h2
  have h := epsteinTheta_term_le z one_pos x
  by_cases hx : x = 0
  · simp only [hx, ↓reduceIte, zero_mul]
    exact mul_nonneg (by positivity) (epsteinTerm_nonneg _ _ _)
  · simp only [hx, ↓reduceIte, one_mul, zero_add, mul_one] at h ⊢
    exact h

/-- **Theta bound on `𝒟`**: there are `A ≥ 0`, `c > 0` with `Θ_z(t) − 1 ≤ A y² e^{−c(t − 1)/y}` for
`z ∈ 𝒟`, `t ≥ 1`. -/
theorem exists_epsteinTheta_sub_one_le_fd :
    ∃ A c : ℝ, 0 ≤ A ∧ 0 < c ∧ ∀ z ∈ fd, ∀ t : ℝ, 1 ≤ t →
      epsteinTheta z t - 1 ≤ A * z.im ^ 2 * Real.exp (-(c * (t - 1) / z.im)) := by
  have hr := r₀_pos
  refine ⟨2 / π ^ 2 * (2 / r₀ ^ 2) ^ 2 * realEisenstein 2 UpperHalfPlane.I, π * r₀ ^ 2, ?_,
    by positivity, fun z hz t ht ↦ ?_⟩
  · have : 0 ≤ realEisenstein 2 UpperHalfPlane.I := tsum_nonneg fun _ ↦ epsteinTerm_nonneg _ _ _
    positivity
  have hy := z.im_pos
  have h1 := epsteinTheta_sub_one_le z ht
  have hexp : Real.exp (-(π * (r z ^ 2 / z.im)) * (t - 1)) ≤
      Real.exp (-(π * r₀ ^ 2 * (t - 1) / z.im)) := by
    apply Real.exp_le_exp.mpr
    have hrr : r₀ ^ 2 ≤ r z ^ 2 := pow_le_pow_left₀ hr.le (r₀_le_r hz) 2
    have ht1 : 0 ≤ t - 1 := by linarith
    have : π * r₀ ^ 2 * (t - 1) / z.im ≤ π * (r z ^ 2 / z.im) * (t - 1) := by
      rw [show π * (r z ^ 2 / z.im) * (t - 1) = π * r z ^ 2 * (t - 1) / z.im by ring]
      gcongr
    linarith
  have hθ1 : epsteinTheta z 1 - 1 ≤ 2 / π ^ 2 * (2 / r₀ ^ 2) ^ 2 * realEisenstein 2 UpperHalfPlane.I * z.im ^ 2 := by
    refine (epsteinTheta_one_sub_one_le z).trans ?_
    have h2 := realEisenstein_le_I (by norm_num : (1 : ℝ) < 2) hz
    rw [Real.rpow_two] at h2
    calc 2 / π ^ 2 * realEisenstein 2 z
        ≤ 2 / π ^ 2 * ((2 * z.im / r₀ ^ 2) ^ 2 * realEisenstein 2 UpperHalfPlane.I) := by gcongr
      _ = 2 / π ^ 2 * (2 / r₀ ^ 2) ^ 2 * realEisenstein 2 UpperHalfPlane.I * z.im ^ 2 := by ring
  have hθ0 := epsteinTheta_sub_one_nonneg z one_pos
  calc epsteinTheta z t - 1
      ≤ Real.exp (-(π * (r z ^ 2 / z.im)) * (t - 1)) * (epsteinTheta z 1 - 1) := h1
    _ ≤ Real.exp (-(π * r₀ ^ 2 * (t - 1) / z.im)) *
        (2 / π ^ 2 * (2 / r₀ ^ 2) ^ 2 * realEisenstein 2 UpperHalfPlane.I * z.im ^ 2) :=
        mul_le_mul hexp hθ1 hθ0 (Real.exp_pos _).le
    _ = _ := by ring

theorem continuous_epsteinForm (x : Fin 2 → ℤ) : Continuous fun z : ℍ ↦ epsteinForm z x := by
  unfold epsteinForm
  exact (((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const).norm.pow 2).div
    UpperHalfPlane.continuous_im fun z ↦ z.im_ne_zero

/-- `(t, z) ↦ Θ_z(t)` is measurable. -/
theorem measurable_epsteinTheta_uncurry :
    Measurable fun p : ℝ × ℍ ↦ epsteinTheta p.2 p.1 := by
  unfold epsteinTheta
  refine Measurable.tsum fun x ↦ ?_
  exact (Real.continuous_exp.comp ((continuous_const.mul
    ((continuous_epsteinForm x).comp continuous_snd)).mul continuous_fst)).measurable

/-- `Θ_z` is antitone in `t > 0`. -/
theorem epsteinTheta_anti (z : ℍ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    epsteinTheta z t ≤ epsteinTheta z s := by
  unfold epsteinTheta
  refine (summable_epsteinTheta_term z (hs.trans_le hst)).tsum_le_tsum (fun x ↦ ?_)
    (summable_epsteinTheta_term z hs)
  apply Real.exp_le_exp.mpr
  have := epsteinForm_nonneg z x
  have := Real.pi_pos
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (epsteinForm_nonneg z x)) (sub_nonneg.mpr hst)]

theorem measurable_epsteinTheta (t : ℝ) : Measurable fun z : ℍ ↦ epsteinTheta z t := by
  unfold epsteinTheta
  exact Measurable.tsum fun x ↦ (Real.continuous_exp.comp
    ((continuous_const.mul (continuous_epsteinForm x)).mul continuous_const)).measurable

/-- `Θ_z(t) − 1 = (Θ_z(1/t) − 1)/t + (1/t − 1)`. -/
theorem epsteinTheta_sub_one_eq_inv (z : ℍ) {t : ℝ} (ht : 0 < t) :
    epsteinTheta z t - 1 = (1 / t) * (epsteinTheta z (1 / t) - 1) + (1 / t - 1) := by
  have h := epsteinTheta_inv z (one_div_pos.mpr ht)
  rw [one_div_one_div] at h
  rw [h]
  field_simp
  ring

/-- `e^{−u} ≤ n!/uⁿ` for `u > 0`. -/
theorem exp_neg_le_factorial_div {u : ℝ} (hu : 0 < u) (n : ℕ) :
    Real.exp (-u) ≤ n.factorial / u ^ n := by
  have h := Real.pow_div_factorial_le_exp u hu.le n
  rw [div_le_iff₀ (by positivity)] at h
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos u) (by positivity), one_mul,
    mul_comm]
  exact h

/-! ## Kernels -/

/-- A **Rankin–Selberg kernel**: a continuous nonnegative function on `ℍ` whose moments
`∫_𝒟 F y^σ dμ` are finite for `σ > 2`. -/
structure IsKernel (F : ℍ → ℝ) : Prop where
  continuous : Continuous F
  nonneg : ∀ z, 0 ≤ F z
  integrableOn_rpow_of_two_lt : ∀ σ : ℝ, 2 < σ → IntegrableOn (fun z ↦ F z * z.im ^ σ) fdo

theorem one_half_lt_im_of_mem_fdo {z : ℍ} (hz : z ∈ fdo) : 1 / 2 < z.im := by
  have h := three_lt_four_mul_im_sq_of_mem_fdo hz
  have := z.im_pos
  nlinarith

variable {F : ℍ → ℝ}

/-- **All moments are finite**: `∫_𝒟 F y^σ dμ < ∞` for every real `σ` (since `y > 1/2` on `𝒟`). -/
theorem IsKernel.integrableOn_rpow (hF : IsKernel F) (σ : ℝ) :
    IntegrableOn (fun z ↦ F z * z.im ^ σ) fdo := by
  rcases lt_or_ge 3 σ with h3 | h3
  · exact hF.integrableOn_rpow_of_two_lt σ (by linarith)
  have hI := (hF.integrableOn_rpow_of_two_lt 3 (by norm_num)).const_mul ((1 / 2 : ℝ) ^ (σ - 3))
  refine hI.mono' ((hF.continuous.measurable.mul
    (UpperHalfPlane.continuous_im.measurable.pow_const σ)).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' isOpen_fdo.measurableSet).mpr (Eventually.of_forall fun z hz ↦ ?_)
  have hy := z.im_pos
  have hy2 := one_half_lt_im_of_mem_fdo hz
  have hF0 := hF.nonneg z
  rw [Real.norm_of_nonneg (mul_nonneg hF0 (Real.rpow_nonneg hy.le _))]
  have hsplit : z.im ^ σ = z.im ^ (σ - 3) * z.im ^ (3 : ℝ) := by
    rw [← Real.rpow_add hy]; ring_nf
  have hle : z.im ^ (σ - 3) ≤ (1 / 2 : ℝ) ^ (σ - 3) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hy2.le (by linarith)
  rw [hsplit]
  calc F z * (z.im ^ (σ - 3) * z.im ^ (3 : ℝ))
      ≤ F z * ((1 / 2 : ℝ) ^ (σ - 3) * z.im ^ (3 : ℝ)) := by gcongr
    _ = (1 / 2 : ℝ) ^ (σ - 3) * (F z * z.im ^ (3 : ℝ)) := by ring

theorem IsKernel.integrableOn (hF : IsKernel F) : IntegrableOn F fdo := by
  refine (hF.integrableOn_rpow 0).congr_fun (fun z _ ↦ ?_) isOpen_fdo.measurableSet
  simp

/-! ## The theta function `Φ` of a kernel -/

/-- `Φ(t) = ∫_𝒟 F (Θ_z(t) − 1) dμ`. -/
noncomputable def kernelTheta (F : ℍ → ℝ) (t : ℝ) : ℝ := ∫ z in fdo, F z * (epsteinTheta z t - 1)

theorem IsKernel.integrableOn_theta_of_one_le (hF : IsKernel F) {t : ℝ} (ht : 1 ≤ t) :
    IntegrableOn (fun z : ℍ ↦ F z * (epsteinTheta z t - 1)) fdo := by
  obtain ⟨A, c, hA, hc, hθ⟩ := exists_epsteinTheta_sub_one_le_fd
  have hI := (hF.integrableOn_rpow 2).const_mul A
  refine hI.mono' (((hF.continuous).measurable.mul
    ((measurable_epsteinTheta t).sub measurable_const)).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' isOpen_fdo.measurableSet).mpr (Eventually.of_forall fun z hz ↦ ?_)
  have h0 := epsteinTheta_sub_one_nonneg z (one_pos.trans_le ht)
  have hw := hF.nonneg z
  rw [Real.norm_of_nonneg (mul_nonneg hw h0), Real.rpow_two]
  have hb := hθ z (fdo_subset_fd hz) t ht
  have he : Real.exp (-(c * (t - 1) / z.im)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    have := z.im_pos
    have : 0 ≤ t - 1 := by linarith
    positivity
  calc F z * (epsteinTheta z t - 1)
      ≤ F z * (A * z.im ^ 2 * Real.exp (-(c * (t - 1) / z.im))) :=
        mul_le_mul_of_nonneg_left hb hw
    _ ≤ F z * (A * z.im ^ 2 * 1) := by gcongr
    _ = A * (F z * z.im ^ 2) := by ring

theorem IsKernel.integrableOn_theta (hF : IsKernel F) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun z : ℍ ↦ F z * (epsteinTheta z t - 1)) fdo := by
  rcases le_total 1 t with h1 | h1
  · exact hF.integrableOn_theta_of_one_le h1
  have h1' : 1 ≤ 1 / t := by rw [le_div_iff₀ ht, one_mul]; exact h1
  have h := ((hF.integrableOn_theta_of_one_le h1').const_mul (1 / t)).add
    ((hF.integrableOn).const_mul (1 / t - 1))
  refine IntegrableOn.congr_fun h (fun z _ ↦ ?_) isOpen_fdo.measurableSet
  simp only [Pi.add_apply]
  rw [epsteinTheta_sub_one_eq_inv z ht]
  ring

theorem IsKernel.theta_nonneg (hF : IsKernel F) {t : ℝ} (ht : 0 < t) : 0 ≤ kernelTheta F t :=
  setIntegral_nonneg isOpen_fdo.measurableSet fun z _ ↦
    mul_nonneg (hF.nonneg z) (epsteinTheta_sub_one_nonneg z ht)

theorem IsKernel.theta_anti (hF : IsKernel F) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    kernelTheta F t ≤ kernelTheta F s :=
  setIntegral_mono_on (hF.integrableOn_theta (hs.trans_le hst)) (hF.integrableOn_theta hs)
    isOpen_fdo.measurableSet fun z _ ↦ mul_le_mul_of_nonneg_left
      (by linarith [epsteinTheta_anti z hs hst]) (hF.nonneg z)

/-! ## Decay of `Φ` -/

/-- **`Φ(t) = O(t^{−n})`**: for each `n` there is `K` with `Φ(t) ≤ K t^{−n}` for `t ≥ 2`. -/
theorem IsKernel.exists_theta_le (hF : IsKernel F) (n : ℕ) :
    ∃ K : ℝ, ∀ t : ℝ, 2 ≤ t → kernelTheta F t ≤ K * t ^ (-(n : ℝ)) := by
  obtain ⟨A, c, hA, hc, hθ⟩ := exists_epsteinTheta_sub_one_le_fd
  have hσ : (1 : ℝ) < n + 2 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  set M := ∫ z in fdo, F z * z.im ^ ((n : ℝ) + 2)
  have hM : 0 ≤ M := setIntegral_nonneg isOpen_fdo.measurableSet fun z _ ↦
    mul_nonneg (hF.nonneg z) (Real.rpow_nonneg z.im_pos.le _)
  refine ⟨A * n.factorial * (2 / c) ^ n * M, fun t ht ↦ ?_⟩
  have ht1 : 0 < t - 1 := by linarith
  have hct : 0 < c * (t - 1) := mul_pos hc ht1
  have hpt : ∀ z ∈ fdo, F z * (epsteinTheta z t - 1) ≤
      A * n.factorial / (c * (t - 1)) ^ n * (F z * z.im ^ ((n : ℝ) + 2)) := by
    intro z hz
    have hy := z.im_pos
    have hw := hF.nonneg z
    have hb := hθ z (fdo_subset_fd hz) t (by linarith)
    have hexp : Real.exp (-(c * (t - 1) / z.im)) ≤ n.factorial * z.im ^ n / (c * (t - 1)) ^ n := by
      refine (exp_neg_le_factorial_div (by positivity) n).trans (le_of_eq ?_)
      rw [div_pow]
      field_simp
    have hrp : z.im ^ ((n : ℝ) + 2) = z.im ^ n * z.im ^ 2 := by
      rw [Real.rpow_add hy, Real.rpow_natCast, Real.rpow_two]
    calc F z * (epsteinTheta z t - 1)
        ≤ F z * (A * z.im ^ 2 * Real.exp (-(c * (t - 1) / z.im))) :=
          mul_le_mul_of_nonneg_left hb hw
      _ ≤ F z * (A * z.im ^ 2 * (n.factorial * z.im ^ n / (c * (t - 1)) ^ n)) := by
          gcongr
      _ = A * n.factorial / (c * (t - 1)) ^ n * (F z * z.im ^ ((n : ℝ) + 2)) := by
          rw [hrp]
          field_simp
  have hint := setIntegral_mono_on (hF.integrableOn_theta (by linarith))
    ((hF.integrableOn_rpow _).const_mul (A * n.factorial / (c * (t - 1)) ^ n))
    isOpen_fdo.measurableSet hpt
  rw [integral_const_mul] at hint
  refine hint.trans ?_
  have htn : 0 < t ^ n := by positivity
  have hfac : (0 : ℝ) ≤ A * n.factorial := by positivity
  have h2 : (c * t / 2) ^ n ≤ (c * (t - 1)) ^ n := by
    gcongr
    nlinarith
  have hkey : A * n.factorial / (c * (t - 1)) ^ n ≤ A * n.factorial * (2 / c) ^ n * t ^ (-(n : ℝ)) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
    calc A * n.factorial / (c * (t - 1)) ^ n ≤ A * n.factorial / (c * t / 2) ^ n :=
          div_le_div_of_nonneg_left hfac (by positivity) h2
      _ = A * n.factorial * (2 / c) ^ n * (t ^ n)⁻¹ := by
          rw [div_pow, div_pow, mul_pow]
          field_simp
  calc A * n.factorial / (c * (t - 1)) ^ n * M
      ≤ A * n.factorial * (2 / c) ^ n * t ^ (-(n : ℝ)) * M := mul_le_mul_of_nonneg_right hkey hM
    _ = A * n.factorial * (2 / c) ^ n * M * t ^ (-(n : ℝ)) := by ring

/-! ## The functional-equation pair and the completed Rankin–Selberg function -/

/-! ## The Mellin transform of `Φ` -/

end TauTrack.RankinSelberg
