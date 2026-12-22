module

public import TauTrack.RankinSelberg.Unfolding
public import Mathlib.NumberTheory.ModularForms.Bounds
public import TauTrack.Haberland.PeterssonPlane
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic
public import Backport.Patch.Mathlib.Analysis.Normed.Lp.LpEquiv
public import Backport.Patch.Mathlib.Data.Fin.Tuple.Sort
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Rank
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.NormTrace


/-!
The `ℝ≥0∞`-valued analogue of `Haberland/PeterssonPlane.lean`: for measurable `G : ℍ → ℝ≥0∞`
and measurable `D ⊆ ℍ`,

`∫⁻_D G dμ = ∫⁻_{(x, y) ∈ D} G(x + iy) / y² dx dy`   (`lintegral_upperHalfPlane`),

and the strip `{0 ≤ Re z < 1}` is `[0, 1) × (0, ∞)` in coordinates (`toC_preimage_strip`).

Part of S34(b) in `docs/ROADMAP.md` (Rankin–Selberg, step 5).
-/

@[expose] public section

open Complex MeasureTheory Set
open UpperHalfPlane hiding I
open scoped ENNReal NNReal MatrixGroups

namespace TauTrack.RankinSelberg

open TauTrack.Haberland

/-- **Nonnegative integrals over subsets of `ℍ` as plane integrals.** -/
theorem lintegral_upperHalfPlane (G : ℍ → ℝ≥0∞) (hG : Measurable G) {D : Set ℍ}
    (hD : MeasurableSet D) :
    ∫⁻ τ in D, G τ = ∫⁻ p in toC ⁻¹' (UpperHalfPlane.coe '' D),
      ENNReal.ofReal ((p.2 ^ 2)⁻¹) * G (ofComplex (toC p)) := by
  set H : ℂ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((y.im ^ 2)⁻¹) * G (ofComplex y) with hH
  have hDc : MeasurableSet (UpperHalfPlane.coe '' D) :=
    UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hD
  rw [volume_eq_withDensity, setLIntegral_withDensity_eq_setLIntegral_mul _
    measurable_hypDensity.coe_nnreal_ennreal hG hD]
  have h1 : ∫⁻ τ in D, ((fun z ↦ (hypDensity z : ℝ≥0∞)) * G) τ ∂(volume.comap UpperHalfPlane.coe) =
      ∫⁻ y in UpperHalfPlane.coe '' D, H y := by
    have := measurePreserving_coe.setLIntegral_comp_emb
      UpperHalfPlane.measurableEmbedding_coe H D
    rw [Measure.restrict_restrict hDc,
      inter_eq_self_of_subset_left (image_subset_range _ _)] at this
    rw [← this]
    refine setLIntegral_congr_fun hD fun τ _ ↦ ?_
    simp [hH, hypDensity, ofComplex_apply, ENNReal.ofReal]
  rw [h1]
  have h2 := (Complex.volume_preserving_equiv_real_prod.symm).setLIntegral_comp_preimage_emb
    (Complex.measurableEquivRealProd.symm.measurableEmbedding) H (UpperHalfPlane.coe '' D)
  have hpre : (Complex.measurableEquivRealProd.symm) ⁻¹' (UpperHalfPlane.coe '' D) =
      toC ⁻¹' (UpperHalfPlane.coe '' D) := by
    ext p
    simp [toC_eq_symm]
  rw [← h2, hpre]
  refine setLIntegral_congr_fun (hDc.preimage toC.continuous.measurable) fun p _ ↦ ?_
  simp [hH, toC_eq_symm]

/-- The strip in coordinates. -/
theorem toC_preimage_strip :
    toC ⁻¹' (UpperHalfPlane.coe '' strip) = Ico (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) := by
  ext p
  simp only [mem_preimage, mem_image, strip, mem_ofPred_eq, mem_prod, mem_Ico, mem_Ioi]
  constructor
  · rintro ⟨τ, ⟨h0, h1⟩, hτ⟩
    have hre : τ.re = p.1 := by simpa [toC_apply] using congrArg Complex.re hτ
    have him : τ.im = p.2 := by simpa [toC_apply] using congrArg Complex.im hτ
    exact ⟨⟨hre ▸ h0, hre ▸ h1⟩, him ▸ τ.im_pos⟩
  · rintro ⟨⟨h0, h1⟩, h2⟩
    refine ⟨⟨toC p, by simpa [toC_apply] using h2⟩, ⟨?_, ?_⟩, rfl⟩
    · simpa [toC_apply] using h0
    · simpa [toC_apply] using h1

open scoped Real

/-- **The `y`-integral**: `∫₀^∞ c y^{a−1} e^{−ry} dy = c r^{−a} Γ(a)`, as a nonnegative integral. -/
theorem lintegral_rpow_mul_exp {a r c : ℝ} (ha : 0 < a) (hr : 0 < r) (hc : 0 ≤ c) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (c * (y ^ (a - 1) * Real.exp (-(r * y)))) =
      ENNReal.ofReal (c * ((1 / r) ^ a * Real.Gamma a)) := by
  have hint : IntegrableOn (fun y : ℝ ↦ y ^ (a - 1) * Real.exp (-(r * y))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1) (b := r)
      (by linarith) one_pos hr
    refine this.congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    simp [Real.rpow_one]
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hint.const_mul c)]
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy ↦ ?_)
  exact mul_nonneg hc (mul_nonneg (Real.rpow_nonneg (le_of_lt hy) _) (Real.exp_pos _).le)

/-- The point `x + iy` of `ℍ`. -/
def pt (x : ℝ) {y : ℝ} (hy : 0 < y) : ℍ := ⟨x + y * I, by simpa using hy⟩

theorem coe_pt (x : ℝ) {y : ℝ} (hy : 0 < y) : (pt x hy : ℂ) = x + y * I := rfl

variable {k : ℤ}

theorem ofComplex_toC {p : ℝ × ℝ} (hp : 0 < p.2) : ofComplex (toC p) = pt p.1 hp := by
  apply UpperHalfPlane.ext
  rw [ofComplex_apply_of_im_pos (by simpa [toC_apply] using hp), coe_pt]
  simp [toC_apply]

theorem im_pt (x : ℝ) {y : ℝ} (hy : 0 < y) : (pt x hy).im = y := by
  change ((x : ℂ) + y * I).im = y
  simp

end TauTrack.RankinSelberg
