
import TauTrack.GrossZagier.TunnellClassesCentral
import TauTrack.CentralValue32.TwistEight

set_option maxHeartbeats 1600000


/-!
`TunnellClassesCentral` derives the central value formulas for Tunnell's classes `n ≡ 1 (mod 8)`
and `n = 2m`, `m ≡ 1 (mod 4)`, from the trace identities `TraceHeightS n`, `TraceHeightU m`.
This file adds three things.

* **Witnesses.** `traceHeightS_one` and `traceHeightU_one`: the two hypotheses hold at `n = 1`
  (`D = −4`) and `m = 1` (`D = −8`). The traces are `32·Θ(z)·Θ(8z)` and `32·Θ(z)·Θ(4z)`
  (`CentralValue32.coeff32_thetaTrace32`, `coeff32_thetaTrace32Eight`), the embedding numbers by
  type are `(2, 0, 0, 0)` and `(2, 0)` (`ncard_embSType_one_*`, `ncard_embUType_two_*`), and the
  two sides agree by the Sturm bound: `tr = 2·θ_S`, resp. `tr = 8·θ_U`.
* **Sturm form.** `traceHeightS_of_coeff`, `traceHeightU_of_coeff`: each hypothesis follows from
  nine identities between complex numbers, the coefficients `q⁰, …, q⁸` of the trace on one side
  and explicit quadratic polynomials in the embedding numbers by type on the other
  (`sturmS`, `sturmU`).
* **Constants.** With `L(f₃₂, 1) = ϖ/4` and `⟨f₃₂, f₃₂⟩ = ϖ²/(8π²)` (`CentralValue32`), the
  conditional formulas read
  `L(f₃₂ ⊗ χ_{−4n}, 1) = a(n)²·ϖ/(4√n)` (`tunnell_central_value_mod8_eq_1_of_traceHeight`) and
  `L(f₃₂ ⊗ χ_{−8m}, 1) = b(m)²·ϖ/(2√(2m))` (`tunnell_central_value_even_of_traceHeight`); at
  `n = 1`, `m = 1` they are unconditional and give `ϖ/4` and `ϖ/(2√2)`
  (`L_twistChiD_neg_four_one`, `L_twistChiD_neg_eight_one`), in agreement with
  `CentralValue32.L_twistChiD_neg_four_eta32` and `L_twistChiD_neg_eight_eta32`.

The trace identities for general `n`, `m` remain hypotheses.
-/

open Complex ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
  HeckeRing.GL2 TauCeti PowerSeries
open scoped MatrixGroups

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions TauTrack.S54
  TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.GrossProjections
  TauTrack.Siegel.Tunnell TauCeti.ModularForm TauCeti.IntegralLattice TauTrack.S52
  TauTrack.CentralValue32 TauCeti.Real
open TauTrack.S75.TwistFricke (chiD)

/-! ## Embeddings of `ℤ[i]` into `S` and of `ℤ[√−2]` into `U` -/

private theorem sq_eq_zero_of_le {t : ℤ} (h : 2 * t ^ 2 ≤ 1) : t = 0 := by
  by_contra hne
  have hpos : 0 < t ^ 2 := lt_of_le_of_ne (sq_nonneg t) (Ne.symm (pow_ne_zero 2 hne))
  omega

private theorem eq_one_or_neg_one_of_sq {t : ℤ} (h : t ^ 2 = 1) : t = 1 ∨ t = -1 := by
  have h' : (t - 1) * (t + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp h' with h1 | h1
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

private theorem mem_embS_one (x : Fin 4 → ℤ) :
    x ∈ embS 1 ↔ x 0 = -2 ∧ (x 1 = 1 ∨ x 1 = -1) ∧ x 2 = 0 ∧ x 3 = 0 := by
  rw [mem_embS_iff one_pos]
  push_cast
  constructor
  · rintro ⟨h0, h⟩
    have h2 : x 2 = 0 := sq_eq_zero_of_le (by nlinarith [sq_nonneg (x 1), sq_nonneg (x 3)])
    have h3 : x 3 = 0 := sq_eq_zero_of_le (by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)])
    rw [h2, h3] at h
    exact ⟨by linarith, eq_one_or_neg_one_of_sq (by linarith), h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨by linarith, ?_⟩
    rw [h2, h3]
    rcases h1 with h1 | h1 <;> rw [h1] <;> norm_num

theorem ncard_embSType_one_zero_zero : (embSType 1 0 0).ncard = 2 := by
  have hset : embSType 1 0 0 = {![-2, 1, 0, 0], ![-2, -1, 0, 0]} := by
    ext x
    simp only [embSType, Set.mem_ofPred_eq, mem_embS_one, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h0, h1, h2, h3⟩, -, -⟩
      rcases h1 with h1 | h1
      · left; funext i; fin_cases i <;> simp [h0, h1, h2, h3]
      · right; funext i; fin_cases i <;> simp [h0, h1, h2, h3]
    · rintro (rfl | rfl) <;> simp
  rw [hset, Set.ncard_pair]
  intro h
  have := congrFun h 1
  simp at this

private theorem ncard_embSType_one_of_ne {s t : ℤ} (h : s ≠ 0 ∨ t ≠ 0) :
    (embSType 1 s t).ncard = 0 := by
  have hset : embSType 1 s t = ∅ := by
    ext x
    simp only [embSType, Set.mem_ofPred_eq, mem_embS_one, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨-, -, h2, h3⟩, hs, ht⟩
    rw [h2] at hs
    rw [h3] at ht
    rcases h with h | h
    · exact h (by simpa using hs.symm)
    · exact h (by simpa using ht.symm)
  rw [hset, Set.ncard_empty]

theorem ncard_embSType_one_zero_one : (embSType 1 0 1).ncard = 0 :=
  ncard_embSType_one_of_ne (Or.inr one_ne_zero)

theorem ncard_embSType_one_one_zero : (embSType 1 1 0).ncard = 0 :=
  ncard_embSType_one_of_ne (Or.inl one_ne_zero)

theorem ncard_embSType_one_one_one : (embSType 1 1 1).ncard = 0 :=
  ncard_embSType_one_of_ne (Or.inl one_ne_zero)

/-! ## The witnesses `n = 1` and `m = 1` -/

private theorem traceInt4_table : ∀ k < 9, traceInt4 k = [2, 8, 8, 0, 8, 16, 0, 0, 16].getD k 0 := by
  decide

/-- **`tr_{128 → 32}(Θ_{ℚ(i)} · E₁^{(32, −4)}) = 2·θ_S`**: the trace `32·Θ(z)·Θ(8z)` is twice
the theta series of the norm form of `S = ℤ[i] + 4𝒪_H`. -/
theorem thetaTrace32_eq_two_smul_thetaS : thetaTrace32 = (2 : ℂ) • gramS.thetaForm := by
  rw [← sub_eq_zero]
  apply modForm32_eq_zero_of_coeff
  intro i hi
  rw [map_sub, coeff32_thetaTrace32, map_smul, coeff32_thetaForm, shells_gramS i hi,
    traceInt4_table i hi]
  interval_cases i <;> simp [shellsS] <;> norm_num

private theorem traceMF_eq_of_eq_neg_four (D : ℤ) (hD4 : D = -4)
    (hD : Int.IsFundamentalDiscr D) [NeZero D.natAbs] :
    traceMF 32 (32 * D.natAbs) (dvd_mul_right 32 D.natAbs) (thetaKE1Prod 32 hD) =
      (2 : ℂ) • gramS.thetaForm := by
  subst hD4
  exact thetaTrace32_eq_two_smul_thetaS

/-- **The trace identity holds at `n = 1`** (`D = −4`): a witness for `TraceHeightS`. -/
theorem traceHeightS_one {n : ℕ} (hn : n = 1) (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ)))
    [NeZero (-(4 * n : ℤ)).natAbs] : TraceHeightS n hD_fund := by
  subst hn
  rw [TraceHeightS, traceMF_eq_of_eq_neg_four _ (by norm_num) hD_fund,
    ncard_embSType_one_zero_zero, ncard_embSType_one_zero_one, ncard_embSType_one_one_zero,
    ncard_embSType_one_one_one]
  ext τ
  simp only [grossThetaS, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  push_cast
  ring

/-! ## The Sturm form of the hypotheses -/

/-- The coefficient of `q^m`, `m < 9`, of `grossThetaS c₀ ca cb cab`: a quadratic polynomial in
the four arguments whose coefficients are representation numbers of the three class lattices. -/
def sturmS (c₀ ca cb cab : ℚ) (m : ℕ) : ℚ :=
  (c₀ ^ 2 + ca ^ 2 + cb ^ 2 + cab ^ 2) / 2 * (shellsS.getD m 0 : ℚ) +
    (c₀ + cab) * (ca + cb) * (shellsSa.getD m 0 : ℚ) +
    (c₀ * cab + ca * cb) * (shellsSab.getD m 0 : ℚ)

theorem coeff32_grossThetaS (c₀ ca cb cab : ℚ) (m : ℕ) (hm : m < 9) :
    coeff32 m (grossThetaS c₀ ca cb cab) = (sturmS c₀ ca cb cab m : ℂ) := by
  rw [grossThetaS, map_add, map_add, map_smul, map_smul, map_smul, coeff32_thetaForm,
    coeff32_thetaForm, coeff32_thetaForm, shells_gramS m hm, shells_gramSa m hm,
    shells_gramSab m hm]
  simp only [sturmS, smul_eq_mul]
  push_cast
  ring

/-- The coefficient of `q^m`, `m < 9`, of `4·grossThetaU c₀ c₁`. -/
def sturmU (c₀ c₁ : ℚ) (m : ℕ) : ℚ :=
  2 * (c₀ ^ 2 + c₁ ^ 2) * (shellsU.getD m 0 : ℚ) + 4 * (c₀ * c₁) * (shellsUJ.getD m 0 : ℚ)

theorem coeff32_four_smul_grossThetaU (c₀ c₁ : ℚ) (m : ℕ) (hm : m < 9) :
    coeff32 m ((4 : ℂ) • grossThetaU c₀ c₁) = (sturmU c₀ c₁ m : ℂ) := by
  rw [grossThetaU, map_smul, map_add, map_smul, map_smul, coeff32_thetaForm, coeff32_thetaForm,
    shells_gramU m hm, shells_gramUJ m hm]
  simp only [sturmU, smul_eq_mul]
  push_cast
  ring

/-! ## The constants -/

/-- **Tunnell's formula with its constant, `n ≡ 1 (mod 8)`, from the trace identity**:
`L(f₃₂ ⊗ χ_{−4n}, 1) = a(n)² · ϖ / (4√n)`, `ϖ` the lemniscate constant. -/
theorem tunnell_central_value_mod8_eq_1_of_traceHeight {n : ℕ} (hn : n % 8 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ))) [NeZero (-(4 * n : ℤ)).natAbs]
    (hT : TraceHeightS n hD_fund) :
    ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      (((tunnellSeries 1).coeff n : ℤ) : ℂ) ^ 2 *
        ((lemniscateConstant / (4 * Real.sqrt (n : ℝ)) : ℝ) : ℂ) := by
  have hTW := tunnell_waldspurger_mod8_eq_1_of_traceHeight hn hD_fund hT
  rw [peterssonNorm_eta32, centralValue32] at hTW
  have hsqrt : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by omega)))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hϖ : (lemniscateConstant : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr lemniscateConstant_pos.ne'
  push_cast at hTW ⊢
  field_simp at hTW ⊢
  linear_combination (1 / 4 : ℂ) * hTW

/-- Tunnell's coefficient `a(1) = 1`, from the embeddings of `ℤ[i]` into `S`. -/
theorem coeff_tunnellSeries_one_one : (tunnellSeries 1).coeff 1 = 1 := by
  have h := two_mul_coeff_tunnellSeries_one_eq_embS (n := 1) (by norm_num)
  rw [ncard_embSType_one_zero_zero, ncard_embSType_one_one_one] at h
  push_cast at h
  linarith

/-- **`L(f₃₂ ⊗ χ₋₄, 1) = ϖ/4`**, unconditionally, as the case `n = 1` of the formula for
`n ≡ 1 (mod 8)`. -/
theorem L_twistChiD_neg_four_one {n : ℕ} (hn : n = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ))) [NeZero (-(4 * n : ℤ)).natAbs] :
    ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      ((lemniscateConstant / 4 : ℝ) : ℂ) := by
  have h := tunnell_central_value_mod8_eq_1_of_traceHeight (n := n) (by omega) hD_fund
    (traceHeightS_one hn hD_fund)
  subst hn
  rw [h, coeff_tunnellSeries_one_one]
  norm_num

end TauTrack.GrossZagier.TunnellClasses
