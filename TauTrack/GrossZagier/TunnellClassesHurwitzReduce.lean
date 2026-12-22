
import TauTrack.GrossZagier.TunnellClassesHurwitzFine
import TauTrack.GrossZagier.TunnellClassesHurwitzS
import TauTrack.GrossZagier.TunnellClassesHurwitzU
import TauTrack.S73.LegendreThreeSquares

set_option maxHeartbeats 1600000


/-!
`TunnellClassesHurwitzS/U` reduce the arithmetic identities `GenusCountS n`, `GenusCountU m` to
the count (H) in the Hurwitz order, `hurwitzCount N m = 576·genusSum(m)` for `m < 9`. This file
reduces (H) to two statements about intertwiners in the maximal order:

* `card_vec3_eq`, `hurwitzCount_zero`: **the term `m = 0`**. For `N ≡ 1, 2 (mod 4)`, `N > 1`,
  with `−4N` fundamental, `r₃(N) = 24·c₀`, `c₀ = h(−4N)/2` (`thetaKConstTerm`): Gauss's theorem
  on three squares (`S73.LegendreThreeSquares.gauss'`) and the class number formula
  (`GrossGenus.classNumber_div_card_units_eq_rK_zero`). Hence `hurwitzCount N 0 = 576·c₀²`.
* `rK_two_mul`: `r_K(2m) = r_K(m)` when `D` is even.
* `FineBoundary N`: `fineCount N (4Nm) 0 = 576·c₀·r_K(m)` for `m ≥ 1`, the count of the triples
  with `αb = bβ`, `nrd b = m`.
* `FineInteriorS n`, `FineInteriorU m`: `fineCount N (c·n₁) (32·n₂) = 576·genusTermTw(n₁, n₂)`
  for `n₁, n₂ ≥ 1`, the count of the triples with `nrd(αb + bβ) = c·n₁`, `nrd(αb − bβ) = 32·n₂`
  (`c = 4`, level `8` for `N = n`; `c = 8`, level `4` for `N = 2m`).
* `hurwitzCountS_of_fine`, `hurwitzCountU_of_fine`: these give (H), hence
  `genusCountS_of_fine`, `genusCountU_of_fine` and Tunnell's formulas
  `tunnell_central_value_mod8_eq_1_of_fine`, `tunnell_central_value_even_of_fine`.
-/

open Quaternion Matrix

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions
  TauTrack.S73.HurwitzEmbeddings TauTrack.S73.HurwitzClassOne
  TauTrack.GrossZagier.GrossHeightTunnell TauTrack.GrossZagier.RankinSelbergOne
  TauTrack.GrossZagier.GrossTraceLocal TauTrack.GrossZagier.GrossGenus TauTrack.CentralValue32
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Siegel.Tunnell (tunnellSeries)
open TauCeti.Real (lemniscateConstant)

/-! ## The term `m = 0`: Gauss's theorem on three squares -/

theorem card_vec3_eq_r3 (N : ℕ) : (vec3 N).card = TauTrack.S73.LatticeShells.r3 N := by
  unfold TauTrack.S73.LatticeShells.r3
  refine Finset.card_nbij' (fun a ↦ ![a.1, a.2.1, a.2.2]) (fun k ↦ (k 0, k 1, k 2)) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_coe, mem_vec3] at ha
    rw [Finset.mem_coe, TauTrack.S73.LatticeShells.mem_shell_iff,
      TauTrack.S73.LatticeShells.normSq, Fin.sum_univ_three]
    zify
    simpa [sq_abs] using ha
  · intro k hk
    rw [Finset.mem_coe, TauTrack.S73.LatticeShells.mem_shell_iff,
      TauTrack.S73.LatticeShells.normSq, Fin.sum_univ_three] at hk
    rw [Finset.mem_coe, mem_vec3]
    zify at hk
    simpa [sq_abs] using hk
  · intro a _; rfl
  · intro k _
    funext i
    fin_cases i <;> rfl

/-- **Gauss's theorem for `N ≡ 1, 2 (mod 4)`**: `r₃(N) = 24·c₀ = 12·h(−4N)`. -/
theorem card_vec3_eq {N : ℕ} (hN1 : 1 < N) (hN4 : N % 4 = 1 ∨ N % 4 = 2) {D : ℤ}
    [NeZero D.natAbs] (hD : D = -(4 * N : ℤ)) (hD_fund : Int.IsFundamentalDiscr D) :
    ((vec3 N).card : ℂ) = 24 * thetaKConstTerm hD_fund := by
  have hD_neg : D < 0 := by omega
  have hsqQ : ¬ IsSquare ((D : ℤ) : ℚ) := fun h ↦ by
    have h0 := h.nonneg
    have : ((D : ℤ) : ℚ) < 0 := by exact_mod_cast hD_neg
    linarith
  have hsqZ : ¬ IsSquare D := fun h ↦ by
    have h0 := h.nonneg
    omega
  have : Fact (¬ IsSquare ((D : ℤ) : ℚ)) := ⟨hsqQ⟩
  have : Fact (¬ IsSquare D) := ⟨hsqZ⟩
  have hf : Int.IsFundamentalDiscr (-((4 * N : ℕ) : ℤ)) := by
    have : (-((4 * N : ℕ) : ℤ)) = D := by rw [hD]; push_cast; ring
    rw [this]; exact hD_fund
  have hgauss := TauTrack.S73.LegendreThreeSquares.gauss' N
  rw [TauCeti.hurwitzClassNumber_eq_zero_of_mod_four_eq_one_or_two hN4,
    TauTrack.S73.HurwitzEichler.hurwitzClassNumber_of_fundamental (n := 4 * N) (by omega) hf]
    at hgauss
  have hif : (if 4 * N = 3 then 6 else if 4 * N = 4 then 4 else 2 : ℚ) = 2 := by
    split_ifs with h3 h4 <;> first | rfl | omega
  rw [hif] at hgauss
  have hK2 : Module.finrank ℚ (QuadraticAlgebra ℚ ((D : ℤ) : ℚ) 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two _ _
  have hdiscr : NumberField.discr (QuadraticAlgebra ℚ ((D : ℤ) : ℚ) 0) = -((4 * N : ℕ) : ℤ) := by
    rw [QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hD_fund, hD]; push_cast; ring
  have hcl := TauCeti.BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms_of_discr_eq
    hK2 hdiscr
  have hcnf := classNumber_div_card_units_eq_rK_zero hD_neg hD_fund
  have hu := card_units_O_D hD_neg hD_fund
  have hif2 : (if D = -3 then 6 else if D = -4 then 4 else 2 : ℕ) = 2 := by
    split_ifs with h3 h4 <;> first | rfl | omega
  rw [hif2] at hu
  rw [hu, hcl] at hcnf
  have h1 : ((vec3 N).card : ℚ) = 12 * (TauCeti.primitiveReducedForms (4 * N)).card := by
    rw [card_vec3_eq_r3, hgauss]; ring
  have h2 : ((vec3 N).card : ℂ) = 12 * ((TauCeti.primitiveReducedForms (4 * N)).card : ℂ) := by
    exact_mod_cast h1
  rw [h2, thetaKConstTerm, ← hcnf]
  push_cast
  ring

/-- The triples with `b = 0`. -/
theorem commSet_zero (α β : B2) : commSet α β 0 = {0} := by
  ext b
  simp only [commSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_zero]
  constructor
  · rintro ⟨-, h0, -⟩
    exact (TauTrack.S73.QuaternionOrders.nrd_eq_zero_iff (by norm_num) (by norm_num)).mp h0
  · rintro rfl
    exact ⟨hurwitz.zero_mem, by simp [nrd], 0, by simp [nrd]⟩

theorem hurwitzCount_zero (N : ℕ) : hurwitzCount N 0 = (vec3 N).card ^ 2 := by
  unfold hurwitzCount
  simp only [commSet_zero, Set.ncard_singleton, Finset.sum_const, smul_eq_mul, mul_one, sq]

/-- **(H) at `m = 0`.** -/
theorem hurwitzCount_zero_eq {N : ℕ} (hN1 : 1 < N) (hN4 : N % 4 = 1 ∨ N % 4 = 2) {D : ℤ}
    [NeZero D.natAbs] (hD : D = -(4 * N : ℤ)) (hD_fund : Int.IsFundamentalDiscr D) :
    (hurwitzCount N 0 : ℂ) = 576 * thetaKConstTerm hD_fund ^ 2 := by
  rw [hurwitzCount_zero]
  push_cast
  rw [card_vec3_eq hN1 hN4 hD hD_fund]
  ring

/-! ## `r_K` at even arguments -/

/-- `r_K(2m) = r_K(m)` when `D` is even (`2` ramifies). -/
theorem rK_two_mul {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D)
    (h2 : 2 ∣ D.natAbs) (m : ℕ) : rK hD_fund (2 * m) = rK hD_fund m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  unfold rK
  symm
  refine Finset.sum_subset (Nat.divisors_subset_of_dvd (by omega) (dvd_mul_left m 2)) ?_
  intro d hd hd'
  rw [Nat.mem_divisors] at hd hd'
  have hev : 2 ∣ d := by
    by_contra hodd
    have hcop : Nat.Coprime d 2 := (Nat.coprime_comm.mp
      ((Nat.prime_two.coprime_iff_not_dvd).mpr hodd))
    exact hd' ⟨hcop.dvd_of_dvd_mul_left hd.1, hm.ne'⟩
  have hnu : ¬ IsUnit ((d : ℕ) : ZMod D.natAbs) := by
    rw [ZMod.isUnit_iff_coprime]
    intro hcop
    have := Nat.dvd_gcd hev h2
    rw [hcop] at this
    omega
  exact_mod_cast (chiD hD_fund).map_nonunit hnu

theorem rK_four_mul {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D)
    (h2 : 2 ∣ D.natAbs) (m : ℕ) : rK hD_fund (4 * m) = rK hD_fund m := by
  rw [show 4 * m = 2 * (2 * m) by ring, rK_two_mul hD_fund h2, rK_two_mul hD_fund h2]

theorem rK_eight_mul {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D)
    (h2 : 2 ∣ D.natAbs) (m : ℕ) : rK hD_fund (8 * m) = rK hD_fund m := by
  rw [show 8 * m = 2 * (4 * m) by ring, rK_two_mul hD_fund h2, rK_four_mul hD_fund h2]

/-! ## The two statements about intertwiners -/

/-- **The boundary count**: the triples `(α, β, b)` with `αb = bβ` and `nrd b = m` number
`576·c₀·r_K(m)`. -/
def FineBoundary (N : ℕ) {D : ℤ} [NeZero D.natAbs] (hD_fund : Int.IsFundamentalDiscr D) : Prop :=
  ∀ m, 0 < m → (fineCount N (4 * N * m) 0 : ℂ) = 576 * (thetaKConstTerm hD_fund * rK hD_fund m)

section ClassS

variable {n : ℕ} [NeZero n]

/-- **The interior count for `N = n ≡ 1 (mod 8)`**: the triples with `nrd(αb + bβ) = 4n₁` and
`nrd(αb − bβ) = 32n₂` number `576·genusTermTw 8 (n₁, n₂)`. -/
def FineInteriorS (n : ℕ) [NeZero n] (hDo : Int.IsFundamentalDiscr (n : ℤ)) : Prop :=
  ∀ m n₁ n₂, 0 < n₁ → 0 < n₂ → n₁ + 8 * n₂ = m * n →
    (fineCount n (4 * n₁) (32 * n₂) : ℂ) =
      576 * genusTermTw 8 hDo (fun k ↦ (chi4Int k : ℂ)) n₁ n₂

/-- **(H) for `n ≡ 1 (mod 8)` from the boundary and interior counts.** -/
theorem hurwitzCountS_of_fine (hn : n % 8 = 1) (hn1 : 1 < n)
    (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ))) [NeZero (-(4 * n : ℤ)).natAbs]
    (hDo : Int.IsFundamentalDiscr (n : ℤ)) (hB : FineBoundary n hD_fund)
    (hI : FineInteriorS n hDo) : HurwitzCountS n hD_fund hDo := by
  intro m _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [genusSumS, oddTraceRHS, ↓reduceIte]
    exact hurwitzCount_zero_eq hn1 (Or.inl (by omega)) rfl hD_fund
  · have hcop : Nat.Coprime 8 n :=
      (Nat.Coprime.pow_left 3 ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)) :
        Nat.Coprime (2 ^ 3) n)
    have h2 : 2 ∣ (-(4 * n : ℤ)).natAbs := ⟨2 * n, by omega⟩
    have key := hurwitzCount_of_fine (N := n) (c := 4) (L := 8) (Do := n) (by omega) rfl
      (by norm_num) hcop (thetaKConstTerm hD_fund) (rK hD_fund)
      (genusTermTw 8 hDo (fun k ↦ (chi4Int k : ℂ))) (rK_eight_mul hD_fund h2) hB hI hm
    have hm0 : m ≠ 0 := hm.ne'
    simp only [key, genusSumS, oddTraceRHS, hm0, ↓reduceIte, genusInteriorTw, Int.natAbs_natCast]

/-- **`GenusCountS n` from the boundary and interior counts.** -/
theorem genusCountS_of_fine (hn : n % 8 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ))) [NeZero (-(4 * n : ℤ)).natAbs]
    (hDo : Int.IsFundamentalDiscr (n : ℤ)) (hB : FineBoundary n hD_fund)
    (hI : FineInteriorS n hDo) : GenusCountS n hD_fund hDo := by
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  · exact genusCountS_of_hurwitzCountS hn hD_fund hDo
      (hurwitzCountS_of_fine hn hn1 hD_fund hDo hB hI)
  · exact genusCountS_one (by have := NeZero.pos n; omega) hD_fund hDo

end ClassS

section ClassU

variable {m : ℕ} [NeZero m]

/-- **The interior count for `N = 2m`, `m ≡ 1 (mod 4)`**: the triples with
`nrd(αb + bβ) = 8n₁` and `nrd(αb − bβ) = 32n₂` number `576·genusTermTw 4 (n₁, n₂)`. -/
def FineInteriorU (m : ℕ) [NeZero m] (hDo : Int.IsFundamentalDiscr (m : ℤ)) : Prop :=
  ∀ k n₁ n₂, 0 < n₁ → 0 < n₂ → n₁ + 4 * n₂ = k * m →
    (fineCount (2 * m) (8 * n₁) (32 * n₂) : ℂ) =
      576 * genusTermTw 4 hDo (fun j ↦ (chi8Int j : ℂ)) n₁ n₂

/-- **(H) for `n = 2m`, `m ≡ 1 (mod 4)`, from the boundary and interior counts.** -/
theorem hurwitzCountU_of_fine (hm : m % 4 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ))) [NeZero (-(8 * m : ℤ)).natAbs]
    (hDo : Int.IsFundamentalDiscr (m : ℤ)) (hB : FineBoundary (2 * m) hD_fund)
    (hI : FineInteriorU m hDo) : HurwitzCountU m hD_fund hDo := by
  intro k _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [genusSumU, oddTraceRHS, ↓reduceIte]
    exact hurwitzCount_zero_eq (N := 2 * m) (by omega) (Or.inr (by omega))
      (by push_cast; ring) hD_fund
  · have hcop : Nat.Coprime 4 m :=
      (Nat.Coprime.pow_left 2 ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)) :
        Nat.Coprime (2 ^ 2) m)
    have h2 : 2 ∣ (-(8 * m : ℤ)).natAbs := ⟨4 * m, by omega⟩
    have key := hurwitzCount_of_fine (N := 2 * m) (c := 8) (L := 4) (Do := m) (by omega)
      (by ring) (by norm_num) hcop (thetaKConstTerm hD_fund) (rK hD_fund)
      (genusTermTw 4 hDo (fun j ↦ (chi8Int j : ℂ))) (rK_four_mul hD_fund h2) hB hI hk
    have hk0 : k ≠ 0 := hk.ne'
    simp only [key, genusSumU, oddTraceRHS, hk0, ↓reduceIte, genusInteriorTw, Int.natAbs_natCast]

/-- **`GenusCountU m` from the boundary and interior counts.** -/
theorem genusCountU_of_fine (hm : m % 4 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ))) [NeZero (-(8 * m : ℤ)).natAbs]
    (hDo : Int.IsFundamentalDiscr (m : ℤ)) (hB : FineBoundary (2 * m) hD_fund)
    (hI : FineInteriorU m hDo) : GenusCountU m hD_fund hDo :=
  genusCountU_of_hurwitzCountU hm hD_fund hDo (hurwitzCountU_of_fine hm hD_fund hDo hB hI)

end ClassU

end TauTrack.GrossZagier.TunnellClasses
