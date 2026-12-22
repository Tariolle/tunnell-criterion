
import TauTrack.CentralValue32.JacobiQuartic
import TauTrack.S56.CentralValue27Fermat
import TauTrack.S56.HalfPlaneLifts


/-!
With `w` in `(0, 1)`, `p_k = ∏(1 − w^{kn})` (`rev` of `P`, `P₂`, `P₄`), `φ = Σ w^{t²}` and
`θ = φ(−w)` evaluated on the interval:

* `lemSeries = P(w²)²·P(w⁴)²`, `lemG` its sum: `η(4z)²η(8z)² = w^{1/2}·lemG(w)` at `w = e^{4πiz}`;
* `lemX = θ/φ`, the coordinate `X` on the quartic `X⁴ + Y⁴ = 1` (`Y = 2w^{1/4}ψ(w²)/φ`);
* `hasDerivAt_lemX`: its derivative is `−4·(p₄⁸/p₂⁴)·X` (`lemniscate_deriv_series`);
* `one_sub_lemX_pow_four`: `1 − X⁴ = 16w·p₄⁸/(p₂⁴φ⁴)`, Jacobi's quartic identity on the interval;
* `lemX_image`: `X` maps `(0, 1)` onto `(0, 1)` (`X(0) = 1`, `X ≤ 1 − w`, strictly decreasing);
* `integrand_eq`: `|X′|·(1 − X⁴)^{−1/2} = w^{−1/2}·p₂²p₄²`;
* **`lemniscateSide`**: `∫₀¹ w^{−1/2}·P(w²)²P(w⁴)² dw = ∫₀¹ dX/√(1 − X⁴)`, by Mathlib's
  `integral_image_eq_integral_abs_deriv_smul`.

The right side is half the lemniscate constant. The same route at conductor 27 is
`S56/CentralValue27Fermat.lean`, whose `Conv` and `rev` lemmas are used here.
-/

open PowerSeries Filter Topology MeasureTheory Set

namespace TauTrack.CentralValue32

open TauTrack TauTrack.S52 TauTrack.S54 TauTrack.S54.Lattice TauTrack.S56

local notation "P" => pentagonalSeries ℤ
local notation "P₂" => expand 2 two_ne_zero (pentagonalSeries ℤ)
local notation "P₄" => expand 4 four_ne_zero (pentagonalSeries ℤ)

/-! ### The objects -/

/-- `P(w²)²·P(w⁴)²`: the form `η(4z)²η(8z)²` in the variable `w = q²`, without its factor
`w^{1/2}`. -/
noncomputable def lemSeries : ℤ⟦X⟧ := P₂ ^ 2 * P₄ ^ 2

/-- The sum of `lemSeries` at a real point. -/
noncomputable def lemG (w : ℝ) : ℝ := rev lemSeries w

/-- The change of variables along the quartic `X⁴ + Y⁴ = 1`. -/
def LemniscateSide : Prop :=
  ∫ w in (0 : ℝ)..1, w ^ (-(1 / 2) : ℝ) * lemG w =
    ∫ s in (0 : ℝ)..1, (1 - s ^ 4) ^ (-1 / 2 : ℝ)

/-! ### The functions on the interval -/

theorem conv_P2 : Conv P₂ := ⟨_, rep_expand Rep.euler 2 two_ne_zero⟩
theorem conv_P4 : Conv P₄ := ⟨_, rep_expand Rep.euler 4 four_ne_zero⟩
theorem conv_phi : Conv phi := ⟨_, rep_phi⟩
theorem conv_thetaS : Conv thetaS := ⟨_, rep_thetaS_neg⟩

/-- Discharges `Conv` side goals built from `X`, `P`, `P₂`, `P₄`, `φ`, `φ(−x)`, constants, `θ`,
`+`, `−`, `·`. -/
macro "conv32" : tactic =>
  `(tactic| first
    | assumption
    | repeat' first
        | exact conv_X | exact conv_P | exact conv_P2 | exact conv_P4 | exact conv_phi
        | exact conv_thetaS | exact Conv.one
        | exact Conv.ofNat _ | exact Conv.const _
        | apply Conv.mul | apply Conv.add | apply Conv.sub | apply Conv.neg | apply Conv.pow
        | apply Conv.thetaD)

theorem abs_pow_lt_one {x : ℝ} (hx : |x| < 1) {k : ℕ} (hk : k ≠ 0) : |x ^ k| < 1 := by
  rw [abs_pow]
  exact pow_lt_one₀ (abs_nonneg x) hx hk

theorem rev_expand_pent (k : ℕ) (hk : k ≠ 0) {x : ℝ} (hx : |x| < 1) :
    rev (expand k hk P) x = eulerR (x ^ k) := by
  have h := rep_ofReal_rev (rep_expand Rep.euler k hk) hx
  beta_reduce at h
  have h2 := ofReal_eulerR (abs_pow_lt_one hx hk)
  push_cast at h2
  rw [h2] at h
  exact_mod_cast h.symm

theorem rev_P2_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 0 < rev P₂ x := by
  rw [rev_expand_pent 2 two_ne_zero (abs_lt_one_of h0 h1)]
  exact eulerR_pos (pow_nonneg h0 2) (pow_lt_one₀ h0 h1 two_ne_zero)

theorem rev_P4_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 0 < rev P₄ x := by
  rw [rev_expand_pent 4 four_ne_zero (abs_lt_one_of h0 h1)]
  exact eulerR_pos (pow_nonneg h0 4) (pow_lt_one₀ h0 h1 four_ne_zero)

theorem coeff_phi_nonneg (n : ℕ) : 0 ≤ coeff n phi := by
  rw [coeff_phi]
  split_ifs <;> norm_num

theorem one_le_rev_phi {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 1 ≤ rev phi x := by
  have hx : |x| < 1 := abs_lt_one_of h0 h1
  have hs := rep_summable_rev rep_phi hx
  have h := hs.le_tsum 0 fun n _ ↦ mul_nonneg (by exact_mod_cast coeff_phi_nonneg n)
    (pow_nonneg h0 n)
  rw [rev]
  refine le_of_eq_of_le ?_ h
  simp [coeff_phi]

theorem rev_phi_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 0 < rev phi x :=
  lt_of_lt_of_le one_pos (one_le_rev_phi h0 h1)

/-! ### The real identities -/

/-- Gauss on the interval: `p² = p₂·θ`. -/
theorem gauss_real {x : ℝ} (hx : |x| < 1) : rev P x ^ 2 = rev P₂ x * rev thetaS x := by
  have h := congrArg (fun A ↦ rev A x) pent_sq_eq_thetaS
  simp (disch := conv32) only [rev_mul', rev_pow'] at h
  exact h

/-- `θ·φ·p₄² = p₂⁴` on the interval. -/
theorem prod_real {x : ℝ} (hx : |x| < 1) :
    rev thetaS x * rev phi x * rev P₄ x ^ 2 = rev P₂ x ^ 4 := by
  have h := congrArg (fun A ↦ rev A x) thetaS_mul_phi
  simp (disch := conv32) only [rev_mul', rev_pow'] at h
  exact h

/-- Jacobi's quartic identity on the interval: `(φ⁴ − θ⁴)·p₂⁴ = 16x·p₄⁸`. -/
theorem quartic_real {x : ℝ} (hx : |x| < 1) :
    (rev phi x ^ 4 - rev thetaS x ^ 4) * rev P₂ x ^ 4 = 16 * x * rev P₄ x ^ 8 := by
  have h := congrArg (fun A ↦ rev A x) jacobi_quartic_pent
  have c16 : (16 : ℤ⟦X⟧) = C 16 := by simp
  simp only [c16] at h
  simp (disch := conv32) only [rev_mul', rev_sub', rev_pow', rev_C _ hx, rev_X hx] at h
  push_cast at h
  exact h

theorem deriv_real {x : ℝ} (hx : |x| < 1) :
    (rev (thetaD thetaS) x * rev phi x - rev thetaS x * rev (thetaD phi) x) * rev P₂ x ^ 4 =
      -(4 * x * rev P₄ x ^ 8 * rev thetaS x * rev phi x) := by
  have h := congrArg (fun A ↦ rev A x) lemniscate_deriv_series
  have c4 : (4 : ℤ⟦X⟧) = C 4 := by simp
  simp only [c4] at h
  simp (disch := conv32) only [rev_mul', rev_sub', rev_neg', rev_pow', rev_C _ hx, rev_X hx] at h
  push_cast at h
  exact h

theorem lemG_eq {x : ℝ} (hx : |x| < 1) : lemG x = rev P₂ x ^ 2 * rev P₄ x ^ 2 := by
  rw [lemG, lemSeries]
  simp (disch := conv32) only [rev_mul', rev_pow']

theorem rev_thetaS_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 0 < rev thetaS x := by
  have hg := gauss_real (abs_lt_one_of h0 h1)
  have hp := rev_P_pos h0 h1
  have h2 := rev_P2_pos h0 h1
  have he : rev thetaS x = rev P x ^ 2 / rev P₂ x := by
    field_simp
    linarith
  rw [he]
  positivity

/-! ### The function `X = φ(−w)/φ(w)` on `(0, 1)` -/

/-- `X = θ/φ` on the real interval. -/
noncomputable def lemX (x : ℝ) : ℝ := rev thetaS x / rev phi x

/-- Its derivative, `−4·(p₄⁸/p₂⁴)·X`. -/
noncomputable def lemX' (x : ℝ) : ℝ :=
  -(4 * rev P₄ x ^ 8 / rev P₂ x ^ 4 * (rev thetaS x / rev phi x))

theorem hasDerivAt_lemX {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt lemX (lemX' x) x := by
  have hx' := abs_lt_one_of hx.1.le hx.2
  obtain ⟨dT, edT⟩ := rep_hasDerivAt_rev rep_thetaS_neg hx'
  obtain ⟨dA, edA⟩ := rep_hasDerivAt_rev rep_phi hx'
  have h2 := rev_P2_pos hx.1.le hx.2
  have h4 := rev_P4_pos hx.1.le hx.2
  have ha := rev_phi_pos hx.1.le hx.2
  have hd := dT.div dA ha.ne'
  refine (show HasDerivAt lemX _ x from hd).congr_deriv ?_
  have key := deriv_real hx'
  rw [← edT, ← edA] at key
  refine mul_left_cancel₀ hx.1.ne' ?_
  unfold lemX'
  field_simp
  linear_combination key

theorem lemX'_neg {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : lemX' x < 0 := by
  have h2 := rev_P2_pos hx.1.le hx.2
  have h4 := rev_P4_pos hx.1.le hx.2
  have ha := rev_phi_pos hx.1.le hx.2
  have ht := rev_thetaS_pos hx.1.le hx.2
  unfold lemX'
  have : 0 < 4 * rev P₄ x ^ 8 / rev P₂ x ^ 4 * (rev thetaS x / rev phi x) :=
    mul_pos (div_pos (mul_pos (by norm_num) (pow_pos h4 8)) (pow_pos h2 4)) (div_pos ht ha)
  linarith

theorem lemX_strictAntiOn : StrictAntiOn lemX (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun x hx ↦ (hasDerivAt_lemX hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  rw [(hasDerivAt_lemX hx).deriv]
  exact lemX'_neg hx

theorem lemX_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < lemX x := by
  have ha := rev_phi_pos hx.1.le hx.2
  have ht := rev_thetaS_pos hx.1.le hx.2
  unfold lemX
  positivity

/-- `1 − X⁴ = 16x·p₄⁸/(p₂⁴φ⁴)`. -/
theorem one_sub_lemX_pow_four {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    1 - lemX x ^ 4 = 16 * x * rev P₄ x ^ 8 / (rev P₂ x ^ 4 * rev phi x ^ 4) := by
  have h2 := rev_P2_pos hx.1.le hx.2
  have ha := rev_phi_pos hx.1.le hx.2
  have hJ := quartic_real (abs_lt_one_of hx.1.le hx.2)
  unfold lemX
  field_simp
  linear_combination hJ

theorem lemX_lt_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : lemX x < 1 := by
  have h2 := rev_P2_pos hx.1.le hx.2
  have h4 := rev_P4_pos hx.1.le hx.2
  have ha := rev_phi_pos hx.1.le hx.2
  have h := one_sub_lemX_pow_four hx
  have hpos : 0 < 16 * x * rev P₄ x ^ 8 / (rev P₂ x ^ 4 * rev phi x ^ 4) :=
    div_pos (mul_pos (mul_pos (by norm_num) hx.1) (pow_pos h4 8))
      (mul_pos (pow_pos h2 4) (pow_pos ha 4))
  have hc : lemX x ^ 4 < 1 := by linarith
  exact (pow_lt_one_iff_of_nonneg (lemX_pos hx).le (by norm_num)).mp hc

/-- `∏(1 − xⁿ)² ≤ (1 − x)·∏(1 − x²ⁿ)`: termwise `(1 − t)² ≤ 1 − t²`. -/
theorem eulerR_sq_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    eulerR x ^ 2 ≤ (1 - x) * eulerR (x ^ 2) := by
  have hx : |x| < 1 := abs_lt_one_of h0 h1
  have hx2 := abs_pow_lt_one hx two_ne_zero
  have key : ∀ N : ℕ, (∏ n ∈ Finset.range (N + 1), (1 - x ^ (n + 1))) ^ 2 ≤
      (1 - x) * ∏ n ∈ Finset.range (N + 1), (1 - (x ^ 2) ^ (n + 1)) := by
    intro N
    induction N with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.prod_singleton, pow_one]
      nlinarith [mul_nonneg h0 (sq_nonneg (1 - x))]
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ (fun n ↦ 1 - (x ^ 2) ^ (n + 1)), mul_pow,
        ← mul_assoc]
      have ht0 : 0 ≤ x ^ (N + 1 + 1) := pow_nonneg h0 _
      have ht1 : x ^ (N + 1 + 1) ≤ 1 := pow_le_one₀ h0 h1.le
      have hpow : (x ^ 2) ^ (N + 1 + 1) = (x ^ (N + 1 + 1)) ^ 2 := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hpow]
      refine mul_le_mul ih ?_ (sq_nonneg _) ?_
      · nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
      · refine mul_nonneg (by linarith) (Finset.prod_nonneg fun n _ ↦ ?_)
        have := pow_le_one₀ (pow_nonneg h0 2) (pow_le_one₀ h0 h1.le) (n := n + 1)
        linarith
  have hL : Tendsto (fun N : ℕ ↦ (∏ n ∈ Finset.range (N + 1), (1 - x ^ (n + 1))) ^ 2) atTop
      (𝓝 (eulerR x ^ 2)) :=
    (((multipliable_eulerR hx).hasProd.tendsto_prod_nat).comp (tendsto_add_atTop_nat 1)).pow 2
  have hR : Tendsto (fun N : ℕ ↦ (1 - x) *
      ∏ n ∈ Finset.range (N + 1), (1 - (x ^ 2) ^ (n + 1))) atTop
      (𝓝 ((1 - x) * eulerR (x ^ 2))) :=
    (((multipliable_eulerR hx2).hasProd.tendsto_prod_nat).comp (tendsto_add_atTop_nat 1)).const_mul _
  exact le_of_tendsto_of_tendsto' hL hR key

/-- `X ≤ 1 − x`: `φ(−x) = ∏(1 − xⁿ)²/(1 − x²ⁿ) ≤ 1 − x` and `φ ≥ 1`. -/
theorem lemX_le {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : lemX x ≤ 1 - x := by
  have hx' := abs_lt_one_of hx.1.le hx.2
  have h2 := rev_P2_pos hx.1.le hx.2
  have ha := one_le_rev_phi hx.1.le hx.2
  have ht := rev_thetaS_pos hx.1.le hx.2
  have hsq := eulerR_sq_le hx.1.le hx.2
  rw [← rev_pent hx', ← rev_expand_pent 2 two_ne_zero hx', gauss_real hx'] at hsq
  have hle : rev thetaS x ≤ 1 - x := le_of_mul_le_mul_left (by linarith) h2
  unfold lemX
  rw [div_le_iff₀ (by linarith)]
  have h1x : 0 ≤ 1 - x := by linarith [hx.2]
  nlinarith

theorem constantCoeff_phi : constantCoeff phi = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_phi]
  simp

theorem constantCoeff_thetaS : constantCoeff thetaS = 1 := by
  rw [← rescale_phi, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_phi]
  simp

theorem lemX_zero : lemX 0 = 1 := by
  unfold lemX
  rw [rev_zero, rev_zero, constantCoeff_thetaS, constantCoeff_phi]
  norm_num

theorem continuousAt_lemX_zero : ContinuousAt lemX 0 := by
  have h0 : |(0 : ℝ)| < 1 := by norm_num
  have ht := rep_continuousAt_rev rep_thetaS_neg h0
  have ha := rep_continuousAt_rev rep_phi h0
  have hne : rev phi 0 ≠ 0 := by
    rw [rev_zero, constantCoeff_phi]
    norm_num
  exact ht.div ha hne

/-- `X` maps `(0, 1)` onto `(0, 1)`. -/
theorem lemX_image : lemX '' Ioo 0 1 = Ioo 0 1 := by
  refine Subset.antisymm ?_ fun s hs ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨lemX_pos hx, lemX_lt_one hx⟩
  have ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), s < lemX x :=
    (continuousAt_lemX_zero.eventually (lt_mem_nhds (by rw [lemX_zero]; exact hs.2))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨x₁, hx₁s, hx₁⟩ := (ev.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  set x₂ := max x₁ (1 - s / 2) with hx₂def
  have hx₂ : x₂ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hx₁.1 (le_max_left _ _), max_lt hx₁.2 (by linarith [hs.1])⟩
  have hX2 : lemX x₂ < s := by
    have h1 := lemX_le hx₂
    have h2 : 1 - x₂ ≤ s / 2 := by have := le_max_right x₁ (1 - s / 2); linarith
    linarith [hs.1]
  have hcont : ContinuousOn lemX (Icc x₁ x₂) := fun y hy ↦
    (hasDerivAt_lemX ⟨lt_of_lt_of_le hx₁.1 hy.1, lt_of_le_of_lt hy.2 hx₂.2⟩).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hcs⟩ := intermediate_value_Icc' (le_max_left _ _) hcont ⟨hX2.le, hx₁s.le⟩
  exact ⟨c, ⟨lt_of_lt_of_le hx₁.1 hc.1, lt_of_le_of_lt hc.2 hx₂.2⟩, hcs⟩

/-! ### The change of variables -/

theorem sq_rpow_neg_half {y : ℝ} (hy : 0 ≤ y) : (y ^ 2) ^ (-1 / 2 : ℝ) = y⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
  norm_num [Real.rpow_neg_one]

theorem rpow_neg_half {x : ℝ} (hx : 0 ≤ x) : x ^ (-(1 / 2) : ℝ) = (√x)⁻¹ := by
  rw [Real.rpow_neg hx, ← Real.sqrt_eq_rpow]

/-- The integrands agree: `|X′|·(1 − X⁴)^{−1/2} = x^{−1/2}·G(x)`. -/
theorem integrand_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    |lemX' x| • (1 - lemX x ^ 4) ^ (-1 / 2 : ℝ) = x ^ (-(1 / 2) : ℝ) * lemG x := by
  have hx' := abs_lt_one_of hx.1.le hx.2
  have h2 := rev_P2_pos hx.1.le hx.2
  have h4 := rev_P4_pos hx.1.le hx.2
  have ha := rev_phi_pos hx.1.le hx.2
  have ht := rev_thetaS_pos hx.1.le hx.2
  have hprod := prod_real hx'
  set u := √x with hu
  have hu0 : 0 < u := Real.sqrt_pos.mpr hx.1
  have hu2 : u ^ 2 = x := Real.sq_sqrt hx.1.le
  have hY : 1 - lemX x ^ 4 = (4 * u * rev P₄ x ^ 4 / (rev P₂ x ^ 2 * rev phi x ^ 2)) ^ 2 := by
    rw [one_sub_lemX_pow_four hx, ← hu2]
    field_simp
    ring
  have hbase : 0 ≤ 4 * u * rev P₄ x ^ 4 / (rev P₂ x ^ 2 * rev phi x ^ 2) :=
    (div_pos (mul_pos (mul_pos (by norm_num) hu0) (pow_pos h4 4))
      (mul_pos (pow_pos h2 2) (pow_pos ha 2))).le
  rw [hY, sq_rpow_neg_half hbase, rpow_neg_half hx.1.le, ← hu, lemG_eq hx',
    smul_eq_mul, abs_of_neg (lemX'_neg hx)]
  unfold lemX'
  field_simp
  linear_combination hprod

theorem lemX_injOn : InjOn lemX (Ioo 0 1) := lemX_strictAntiOn.injOn

/-- **The change of variables**: `∫₀¹ w^{−1/2}·G(w) dw = ∫₀¹ ds/√(1 − s⁴)`. -/
theorem lemniscateSide : LemniscateSide := by
  unfold LemniscateSide
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x hx ↦ (hasDerivAt_lemX hx).hasDerivWithinAt) lemX_injOn
    (fun s : ℝ ↦ (1 - s ^ 4) ^ (-1 / 2 : ℝ))
  rw [lemX_image] at h
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, h]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ (integrand_eq hx).symm

end TauTrack.CentralValue32
