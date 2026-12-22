
import TauTrack.GrossZagier.TunnellClassesHurwitzGenusW
import TauTrack.GrossZagier.TunnellClassesHurwitzMain

set_option maxHeartbeats 1600000


/-!
`pairCount_eq_genus` and `genusChar_W_odd` reduce the interior counts `FineInteriorS/U` to two
statements, kept here as named hypotheses:

* `GlueCount` (the gluing count, (Q2) of `docs/TUNNELL-CLASSES-1-2.md` §11.4):
  `fineCount N (cn₁) (32n₂) · 2^{|T'|} = Y(cn₁, 32n₂)`, `T'` the odd primes of `Do` not dividing
  `n₁`: of the `2^{t_odd}` sign patterns of a pair `(y₊, y₋)` at the odd primes of `N`, a fraction
  `2^{−|T'|}` glues to an element `b ∈ 𝒪`;
* `GenusArith` (finite arithmetic of genus characters and divisor sums, (Q1) + (Q3)): for every
  class `W` with `χ_P(W) = χ_P(−1)` at the odd prime discriminants `P | D`,
  `288·Σ_{S ⊆ P(D)} χ_S(W⁻¹)·r_S(cn₁)·r_S(32n₂) = 576·2^{|T'|}·genusTermTw L (n₁, n₂)`.

Both are true (`scripts/numerics/tunnell_classes_hurwitz.py --pairs` asserts (Q2), (QC), (Q1),
(Q3)); neither mentions the other side of the interior identity. From them:
`fineInteriorS_of_glue_arith`, `fineInteriorU_of_glue_arith`, and Tunnell's formulas
`tunnell_central_value_mod8_eq_1_of_glue_arith`, `tunnell_central_value_even_of_glue_arith`.
-/

open Quaternion NumberField Submodule QuadraticAlgebra
open scoped nonZeroDivisors

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.S73.QuaternionOrders TauTrack.S73.OptimalEmbeddingsPic
open TauTrack.S73.HurwitzEmbeddings TauTrack.S73.HurwitzClassOne
open TauTrack.GrossZagier.GrossHeightTunnell TauTrack.GrossZagier.RankinSelbergOne
  TauTrack.GrossZagier.GrossTraceLocal TauTrack.GrossZagier.GrossGenus TauTrack.CentralValue32
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Siegel.Tunnell (tunnellSeries)
open TauCeti.Real (lemniscateConstant)

/-- The genus pair sum `Σ_{S ⊆ P(D)} χ_S(W)·r_S(k₁)·r_S(k₂)`. -/
noncomputable def genusPairSum {D : ℤ} (hD_neg : D < 0) (hfund : Int.IsFundamentalDiscr D)
    (W : letI : Fact (¬ IsSquare (D : ℚ)) := ⟨QuadFieldConj.not_isSquare_rat_of_neg hD_neg⟩
      ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (k₁ k₂ : ℕ) : ℂ :=
  letI : Fact (¬ IsSquare (D : ℚ)) := ⟨QuadFieldConj.not_isSquare_rat_of_neg hD_neg⟩
  ∑ S ∈ (primeDiscrsOf hfund).powerset,
    if hS : S ⊆ primeDiscrsOf hfund then
      let D₁ := ∏ P ∈ S, P
      let D₂ := ∏ Q ∈ primeDiscrsOf hfund \ S, Q
      letI : NeZero D₁.natAbs :=
        neZero_natAbs_of_isFundamentalDiscr (isFundamentalDiscr_prod_subset hfund hS)
      letI : NeZero D₂.natAbs := neZero_natAbs_of_isFundamentalDiscr
        (isFundamentalDiscr_prod_subset hfund Finset.sdiff_subset)
      (genusCharClassGroup hD_neg hfund hS W : ℂ) *
        rGenus D₁ D₂ (isFundamentalDiscr_prod_subset hfund hS)
          (isFundamentalDiscr_prod_subset hfund Finset.sdiff_subset) k₁ *
        rGenus D₁ D₂ (isFundamentalDiscr_prod_subset hfund hS)
          (isFundamentalDiscr_prod_subset hfund Finset.sdiff_subset) k₂
    else 0

/-- The number `|T'|` of odd primes of `Do` not dividing `n₁`. -/
noncomputable def cardT' {Do : ℤ} (hDo : Int.IsFundamentalDiscr Do) (n₁ : ℕ) : ℕ :=
  ((primeDiscrsOf hDo).filter (fun P ↦ ¬ primeOfPrimeDiscr P ∣ n₁)).card

/-- **The gluing count (Q2)**: `fineCount N (cn₁) (32n₂)·2^{|T'|} = Y(cn₁, 32n₂)` whenever
`n₁ + Ln₂ = m·Do`. -/
def GlueCount (N c L Do : ℕ) (hDo : Int.IsFundamentalDiscr (Do : ℤ)) : Prop :=
  ∀ m n₁ n₂, 0 < n₁ → 0 < n₂ → n₁ + L * n₂ = m * Do →
    (fineCount N (c * n₁) (32 * n₂) : ℂ) * 2 ^ cardT' hDo n₁ =
      intertwinerPairCount N (c * n₁) (32 * n₂)

/-- **The genus arithmetic (Q1 + Q3)**: for every class `W` with `χ_P(W) = χ_P(−1)` at the odd
prime discriminants of `D`, `288·Σ_S χ_S(W⁻¹)r_S(cn₁)r_S(32n₂) = 576·2^{|T'|}·genusTermTw`. -/
def GenusArith (c L Do : ℕ) (w : ℕ → ℂ) {D : ℤ} (hD_neg : D < 0)
    (hfund : Int.IsFundamentalDiscr D) (hDo : Int.IsFundamentalDiscr (Do : ℤ)) : Prop :=
  letI : Fact (¬ IsSquare (D : ℚ)) := ⟨QuadFieldConj.not_isSquare_rat_of_neg hD_neg⟩
  letI : NeZero (Do : ℤ).natAbs := neZero_natAbs_of_isFundamentalDiscr hDo
  ∀ W : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
    (∀ P (hP : P ∈ primeDiscrsOf hfund), primeOfPrimeDiscr P ≠ 2 →
      let hP_fund := (isPrimeDiscriminant_of_mem_primeDiscrsOf hfund hP).isFundamentalDiscr
      letI : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_fund
      (genusCharClassGroup hD_neg hfund (Finset.singleton_subset_iff.mpr hP) W : ℂ) =
        chiD hP_fund (-1)) →
    ∀ m n₁ n₂, 0 < n₁ → 0 < n₂ → n₁ + L * n₂ = m * Do →
      288 * genusPairSum hD_neg hfund W⁻¹ (c * n₁) (32 * n₂) =
        576 * 2 ^ cardT' hDo n₁ * genusTermTw L hDo w n₁ n₂

theorem exists_mem_vec3 {N : ℕ} (hN4 : N % 4 = 1 ∨ N % 4 = 2) : ∃ c, c ∈ vec3 N := by
  have h := TauTrack.S73.LegendreThreeSquares.r3_ne_zero_of_mod_eight (n := N) (by omega)
  rw [← card_vec3_eq_r3] at h
  exact Finset.card_ne_zero.mp h

section Core

variable {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)]

local notation "𝕂" => QuadraticAlgebra ℚ (D : ℚ) 0

/-- **The interior identity from gluing and arithmetic**, for one pair `(k₊, k₋)`. -/
theorem fineCount_eq_of_glue_arith {N : ℕ} (hN1 : 1 < N) (hN4 : N % 4 = 1 ∨ N % 4 = 2)
    (hD : D = -(4 * N : ℤ)) (hfund : Int.IsFundamentalDiscr D) {kp km T : ℕ} (hkp : 0 < kp)
    (hkm : 0 < km) {G : ℂ}
    (hglue : (fineCount N kp km : ℂ) * 2 ^ T = intertwinerPairCount N kp km)
    (harith : ∀ W : ClassGroup (𝓞 𝕂),
      (∀ P (hP : P ∈ primeDiscrsOf hfund), primeOfPrimeDiscr P ≠ 2 →
        let hP_fund := (isPrimeDiscriminant_of_mem_primeDiscrsOf hfund hP).isFundamentalDiscr
        letI : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_fund
        (genusCharClassGroup (by omega) hfund (Finset.singleton_subset_iff.mpr hP) W : ℂ) =
          chiD hP_fund (-1)) →
      288 * genusPairSum (by omega) hfund W⁻¹ kp km = 576 * 2 ^ T * G) :
    (fineCount N kp km : ℂ) = 576 * G := by
  obtain ⟨c₀, hc₀⟩ := exists_mem_vec3 hN4
  have hY := pairCount_eq_genus hN1 hN4 hD hfund hc₀ hkp hkm
  have hA := harith (classOf hN4 hD hfund (-c₀) c₀)
    (fun P hP hp2 ↦ genusChar_W_odd hN4 hD hfund hc₀ hP hp2)
  have hT : (2 : ℂ) ^ T ≠ 0 := pow_ne_zero _ two_ne_zero
  apply mul_right_cancel₀ hT
  rw [hglue, hY]
  rw [genusPairSum] at hA
  linear_combination hA

end Core

section ClassS

variable {n : ℕ} [NeZero n]

/-- **`FineInteriorS` from gluing and arithmetic.** -/
theorem fineInteriorS_of_glue_arith (hn : n % 8 = 1) (hn1 : 1 < n)
    (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ))) (hDo : Int.IsFundamentalDiscr (n : ℤ))
    (hG : GlueCount n 4 8 n hDo)
    (hA : GenusArith 4 8 n (fun k ↦ (chi4Int k : ℂ)) (by omega) hD_fund hDo) :
    FineInteriorS n hDo := by
  have hD0 : (-(4 * n : ℤ)) < 0 := by omega
  haveI : Fact (¬ IsSquare ((-(4 * n : ℤ) : ℤ) : ℚ)) :=
    ⟨QuadFieldConj.not_isSquare_rat_of_neg hD0⟩
  haveI : Fact (¬ IsSquare (-(4 * n : ℤ))) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]⟩
  intro m n₁ n₂ h1 h2 h
  exact fineCount_eq_of_glue_arith hn1 (Or.inl (by omega)) rfl hD_fund (by omega) (by omega)
    (hG m n₁ n₂ h1 h2 h) (fun W hW ↦ hA W hW m n₁ n₂ h1 h2 h)

/-- **Tunnell's formula for `n ≡ 1 (mod 8)` from gluing and arithmetic**:
`L(f₃₂ ⊗ χ_{−4n}, 1) = a(n)²·ϖ/(4√n)`. -/
theorem tunnell_central_value_mod8_eq_1_of_glue_arith (hn : n % 8 = 1) (hn1 : 1 < n)
    (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ))) [NeZero (-(4 * n : ℤ)).natAbs]
    (hG : GlueCount n 4 8 n (isFundamentalDiscr_natCast_of_neg_four_mul (by omega) hD_fund))
    (hA : GenusArith 4 8 n (fun k ↦ (chi4Int k : ℂ)) (by omega) hD_fund
      (isFundamentalDiscr_natCast_of_neg_four_mul (by omega) hD_fund)) :
    ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      (((tunnellSeries 1).coeff n : ℤ) : ℂ) ^ 2 *
        ((lemniscateConstant / (4 * Real.sqrt (n : ℝ)) : ℝ) : ℂ) :=
  tunnell_central_value_mod8_eq_1_of_fineInteriorS hn hD_fund
    (fineInteriorS_of_glue_arith hn hn1 hD_fund _ hG hA)

end ClassS

section ClassU

variable {m : ℕ} [NeZero m]

/-- **`FineInteriorU` from gluing and arithmetic.** -/
theorem fineInteriorU_of_glue_arith (hm : m % 4 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ))) (hDo : Int.IsFundamentalDiscr (m : ℤ))
    (hG : GlueCount (2 * m) 8 4 m hDo)
    (hA : GenusArith 8 4 m (fun j ↦ (chi8Int j : ℂ)) (by omega) hD_fund hDo) :
    FineInteriorU m hDo := by
  have hm0 : 0 < m := NeZero.pos m
  have hD0 : (-(8 * m : ℤ)) < 0 := by omega
  haveI : Fact (¬ IsSquare ((-(8 * m : ℤ) : ℤ) : ℚ)) :=
    ⟨QuadFieldConj.not_isSquare_rat_of_neg hD0⟩
  haveI : Fact (¬ IsSquare (-(8 * m : ℤ))) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]⟩
  intro k n₁ n₂ h1 h2 h
  exact fineCount_eq_of_glue_arith (N := 2 * m) (by omega) (Or.inr (by omega))
    (by push_cast; ring) hD_fund (by omega) (by omega)
    (hG k n₁ n₂ h1 h2 h) (fun W hW ↦ hA W hW k n₁ n₂ h1 h2 h)

/-- **Tunnell's formula for `n = 2m`, `m ≡ 1 (mod 4)`, from gluing and arithmetic**:
`L(f₃₂ ⊗ χ_{−8m}, 1) = b(m)²·ϖ/(2√(2m))`. -/
theorem tunnell_central_value_even_of_glue_arith (hm : m % 4 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ))) [NeZero (-(8 * m : ℤ)).natAbs]
    (hG : GlueCount (2 * m) 8 4 m (isFundamentalDiscr_natCast_of_neg_eight_mul hm hD_fund))
    (hA : GenusArith 8 4 m (fun j ↦ (chi8Int j : ℂ)) (by have := NeZero.pos m; omega) hD_fund
      (isFundamentalDiscr_natCast_of_neg_eight_mul hm hD_fund)) :
    ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      (((tunnellSeries 2).coeff m : ℤ) : ℂ) ^ 2 *
        ((lemniscateConstant / (2 * Real.sqrt (2 * m : ℝ)) : ℝ) : ℂ) :=
  tunnell_central_value_even_of_fineInteriorU hm hD_fund
    (fineInteriorU_of_glue_arith hm hD_fund _ hG hA)

end ClassU

end TauTrack.GrossZagier.TunnellClasses
