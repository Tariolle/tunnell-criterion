
import TauTrack.GrossZagier.TunnellClassesHurwitzAssembly

set_option maxHeartbeats 1600000


/-!
`W` carries `φ_{c₀}` to `φ_{−c₀} = −φ_{c₀}`. A vector `z ⊥ c₀` gives a pure quaternion that
anticommutes with `c₀`, i.e. an intertwiner from `φ_{c₀}` to `φ_{−c₀}`; by `exists_sigma` the class
`W` contains an integral ideal of norm `|z|²` (`exists_ideal_classOf_neg`). With `z = c₀ × e_i`,
`|z|² = N − c₀,ᵢ² ≡ −c₀,ᵢ² (mod p)` for an odd `p | N`, whence (`genusChar_W_odd`)

`χ_P(W) = χ_P(−1)` for every odd prime discriminant `P | D`.
-/

open Quaternion NumberField Submodule QuadraticAlgebra
open scoped nonZeroDivisors

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.S73.QuaternionOrders TauTrack.S73.OptimalEmbeddingsPic
open TauTrack.S73.HurwitzEmbeddings TauTrack.S73.HurwitzClassOne

/-- Pure quaternions of orthogonal vectors anticommute: `(−a)z = za` when `a·z = 0`. -/
theorem pureQ_neg_mul_of_dot {a z : ℤ × ℤ × ℤ} (h : a.1 * z.1 + a.2.1 * z.2.1 + a.2.2 * z.2.2 = 0) :
    pureQ (-a).1 (-a).2.1 (-a).2.2 * pureQ z.1 z.2.1 z.2.2 = pureQ z.1 z.2.1 z.2.2 *
      pureQ a.1 a.2.1 a.2.2 := by
  have hq : (a.1 : ℚ) * z.1 + a.2.1 * z.2.1 + a.2.2 * z.2.2 = 0 := by exact_mod_cast h
  ext <;> simp [pureQ] <;> first | ring1 | linear_combination (2 : ℚ) * hq

theorem pureQ_mem_hurwitz (z : ℤ × ℤ × ℤ) : pureQ z.1 z.2.1 z.2.2 ∈ hurwitz := by
  simpa [pureQ] using mem_hurwitz_of_int 0 z.1 z.2.1 z.2.2

theorem nrd_pureQ (z : ℤ × ℤ × ℤ) :
    nrd (pureQ z.1 z.2.1 z.2.2) = ((z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 : ℤ) : ℚ) := by
  simp [nrd, pureQ]

section Field

variable {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)]

local notation "𝕂" => QuadraticAlgebra ℚ (D : ℚ) 0

variable {N : ℕ}

/-- **`W = [−c₀ : c₀]` contains an integral ideal of norm `|z|²` for every `z ⊥ c₀`, `z ≠ 0`.** -/
theorem exists_ideal_classOf_neg (hN4 : N % 4 = 1 ∨ N % 4 = 2) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) {c₀ z : ℤ × ℤ × ℤ} (hc₀ : c₀ ∈ vec3 N)
    (hdot : c₀.1 * z.1 + c₀.2.1 * z.2.1 + c₀.2.2 * z.2.2 = 0)
    (hz : 0 < z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2) :
    ∃ 𝔟 : (Ideal (𝓞 𝕂))⁰, ClassGroup.mk0 𝔟 = classOf hN4 hD hfund (-c₀) c₀ ∧
      (Ideal.absNorm (𝔟 : Ideal (𝓞 𝕂)) : ℤ) = z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 := by
  obtain ⟨𝔦, ⟨g, hg, hgα⟩, e𝔦⟩ := classOf_spec hN4 hD hfund (neg_mem_vec3 hc₀) hc₀
  set y := pureQ z.1 z.2.1 z.2.2
  have hy0 : y ≠ 0 := by
    intro h
    have h1 := nrd_pureQ z
    rw [show pureQ z.1 z.2.1 z.2.2 = y from rfl, h] at h1
    simp only [nrd, QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero,
      QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero] at h1
    have h2 : ((z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 : ℤ) : ℚ) = 0 := by rw [← h1]; ring
    exact hz.ne' (by exact_mod_cast h2)
  have hyc : ∀ x : 𝕂, conj g (phiV hD hc₀) x * y = y * phiV hD hc₀ x := by
    rw [← hgα]
    exact (phiV_comm_iff hD (neg_mem_vec3 hc₀) hc₀ y).mp (pureQ_neg_mul_of_dot hdot)
  obtain ⟨σ, hσ, -, 𝔟, h𝔟, -, hnrd⟩ := exists_sigma hD hfund hc₀ 𝔦 g hg
    (pureQ_mem_hurwitz z) hy0 hyc
  have hnorm : ((Ideal.absNorm 𝔟 : ℕ) : ℤ) = z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 := by
    have h1 := nrd_pureQ z
    rw [show pureQ z.1 z.2.1 z.2.2 = y from rfl, hnrd] at h1
    exact_mod_cast h1
  have h𝔟0 : 𝔟 ≠ ⊥ := by
    rintro rfl
    rw [Ideal.absNorm_bot] at hnorm
    omega
  refine ⟨⟨𝔟, mem_nonZeroDivisors_of_ne_zero h𝔟0⟩, ?_, hnorm⟩
  rw [e𝔦]
  exact ((ClassGroup.mk0_eq_mk0_iff_exists_fraction_ring 𝕂).mpr ⟨σ, hσ, h𝔟.symm⟩).symm

open GrossGenus GrossTraceLocal in
/-- **`χ_P(W) = χ_P(−1)` for an odd prime discriminant `P | D`.** -/
theorem genusChar_W_odd (hN4 : N % 4 = 1 ∨ N % 4 = 2) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) {c₀ : ℤ × ℤ × ℤ} (hc₀ : c₀ ∈ vec3 N) {P : ℤ}
    (hP : P ∈ primeDiscrsOf hfund) (hp2 : primeOfPrimeDiscr P ≠ 2) :
    let hP_fund := (isPrimeDiscriminant_of_mem_primeDiscrsOf hfund hP).isFundamentalDiscr
    letI : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_fund
    (genusCharClassGroup (by omega) hfund (Finset.singleton_subset_iff.mpr hP)
      (classOf hN4 hD hfund (-c₀) c₀) : ℂ) = TauTrack.S75.TwistFricke.chiD hP_fund (-1) := by
  intro hP_fund
  have hD0 : D < 0 := by omega
  have : NeZero D.natAbs := neZero_natAbs_of_isFundamentalDiscr hfund
  have : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_fund
  set p := primeOfPrimeDiscr P with hp_def
  have hp : p.Prime := primeOfPrimeDiscr_prime (isPrimeDiscriminant_of_mem_primeDiscrsOf hfund hP)
  have hPabs : P.natAbs = p := GrossGenusTheory.odd_primeDiscr_natAbs hfund hP hp2
  -- `p ∣ N`
  have hpD : (p : ℤ) ∣ D := by
    have h1 := GrossGenusTheory.dvd_of_mem_primeDiscrsOf hfund hP
    rw [← hPabs]
    exact (Int.natAbs_dvd.mpr h1)
  have hpN : (p : ℤ) ∣ (N : ℤ) := by
    rw [hD, Int.dvd_neg] at hpD
    have hcop : IsCoprime (p : ℤ) 4 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have : Nat.Coprime p 4 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact Nat.Coprime.pow_right 2 ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
      exact_mod_cast this
    exact hcop.dvd_of_dvd_mul_left hpD
  have hc := mem_vec3.mp hc₀
  -- some coordinate of `c₀` is prime to `p`
  have hnot : ¬ ((p : ℤ) ∣ c₀.1 ∧ (p : ℤ) ∣ c₀.2.1 ∧ (p : ℤ) ∣ c₀.2.2) := by
    rintro ⟨h1, h2, h3⟩
    have hsq : (p : ℤ) * p ∣ D := by
      rw [hD, ← hc]
      refine Dvd.dvd.neg_right (Dvd.dvd.mul_left ?_ _)
      have e1 := mul_dvd_mul h1 h1
      have e2 := mul_dvd_mul h2 h2
      have e3 := mul_dvd_mul h3 h3
      rw [sq, sq, sq]
      exact dvd_add (dvd_add e1 e2) e3
    apply GrossGenusTheory.odd_prime_sq_ndvd_disc hfund hp hp2
    have := Int.natAbs_dvd_natAbs.mpr hsq
    simpa [Int.natAbs_mul] using this
  -- the vector `z`, `|z|² = N − c_i²`, `p ∤ c_i`
  obtain ⟨z, ci, hdot, hzn, hci⟩ : ∃ z : ℤ × ℤ × ℤ, ∃ ci : ℤ,
      c₀.1 * z.1 + c₀.2.1 * z.2.1 + c₀.2.2 * z.2.2 = 0 ∧
      z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 = N - ci ^ 2 ∧ ¬ (p : ℤ) ∣ ci := by
    by_cases h1 : (p : ℤ) ∣ c₀.1
    · by_cases h2 : (p : ℤ) ∣ c₀.2.1
      · refine ⟨(c₀.2.1, -c₀.1, 0), c₀.2.2, by ring, by rw [← hc]; ring,
          fun h3 ↦ hnot ⟨h1, h2, h3⟩⟩
      · exact ⟨(-c₀.2.2, 0, c₀.1), c₀.2.1, by ring, by rw [← hc]; ring, h2⟩
    · exact ⟨(0, c₀.2.2, -c₀.2.1), c₀.1, by ring, by rw [← hc]; ring, h1⟩
  have hpk : ¬ (p : ℤ) ∣ z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 := by
    rw [hzn]
    intro h
    have h' : (p : ℤ) ∣ ci ^ 2 := by
      have := dvd_sub hpN h
      simpa using this
    exact hci (Int.Prime.dvd_pow' hp h')
  have hz : 0 < z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 := by
    rcases (show 0 ≤ z.1 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 by positivity).lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ dvd_zero _) hpk
  obtain ⟨𝔟, h𝔟, hnorm⟩ := exists_ideal_classOf_neg hN4 hD hfund hc₀ hdot hz
  have hcop : Nat.Coprime (Ideal.absNorm (𝔟 : Ideal (𝓞 𝕂))) p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    apply hpk
    rw [← hnorm]
    exact_mod_cast h
  have hgen := GrossGenusTheory.genusChar_mk0_eq_chiD hD0 hfund hP 𝔟 hcop
  simp only at hgen
  rw [← h𝔟, hgen]
  -- `χ_P(N − c_i²) = χ_P(−1)`
  have hcast : ((Ideal.absNorm (𝔟 : Ideal (𝓞 𝕂)) : ℕ) : ZMod P.natAbs) =
      ((-1 * ci ^ 2 : ℤ) : ZMod P.natAbs) := by
    have h1 : ((Ideal.absNorm (𝔟 : Ideal (𝓞 𝕂)) : ℕ) : ZMod P.natAbs) =
        (((Ideal.absNorm (𝔟 : Ideal (𝓞 𝕂)) : ℕ) : ℤ) : ZMod P.natAbs) := by push_cast; rfl
    rw [h1, hnorm, hzn, ZMod.intCast_eq_intCast_iff_dvd_sub]
    rw [hPabs]
    have : (-1 * ci ^ 2 - ((N : ℤ) - ci ^ 2)) = -(N : ℤ) := by ring
    rw [this]
    exact (Int.dvd_neg).mpr hpN
  rw [hcast]
  push_cast
  rw [map_mul, map_pow]
  have hsq := GrossGenusTheory.chiD_sq_eq_one_of_coprime hP_fund (a := ci) (by
    rw [hPabs]
    exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h ↦ hci
      (Int.natCast_dvd.mpr h)))))
  have hci_cast : TauTrack.S75.TwistFricke.chiD hP_fund (ci : ZMod P.natAbs) ^ 2 = 1 := hsq
  rw [hci_cast, mul_one]

end Field

end TauTrack.GrossZagier.TunnellClasses
