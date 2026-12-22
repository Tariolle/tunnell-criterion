
import TauTrack.ShimuraKohnen.GaussSign
import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Character


/-!
Local factors of the uniform finite intertwining identity (`TwistDatum.SIdentity`) for all
fundamental discriminants `D < 0`.

* **Odd primes `p`** (`whatP`, `whatP_fourier`): for every odd prime `p`, every `u` with
  `p ∤ u`, and all `a, d, ρ ∈ ℤ`,
  `∑_{k mod p} e(uρk/p) · Ŵ_p^{(u)}(a, 2k, d) = (u/p) · oddConjSign p · √p · Ŵ_p^{(u)}(−d, ρ, a)`.
  Proved in all four cases (`p ∤ a ∧ p ∤ d`, `p ∤ a ∧ p ∣ d`, `p ∣ a ∧ p ∤ d`, `p ∣ a ∧ p ∣ d`)
  directly from `GaussSign.sum_eRat_quad_prime` and `GaussSign.quadGaussP_shift`.
* **2-adic part `D₂ ∈ {1, −4, 8, −8}`** (`what2`, `what2_fourier`): for every valid pair
  `(D₂, v₂)` (`v₂ ≡ 3 mod 4` when `D₂ ∈ {1, 8}`, `v₂ ≡ 1 mod 4` when `D₂ ∈ {−4, −8}`),
  `μ ∈ {0, 1}`, and all `a, d, ρ ∈ ℤ`,
  `∑_{ν mod 2t₂} e(v₂ρν/2t₂) · (Ŵ₂(0, a, ν, d) + (1 − 2μ) Ŵ₂(1, a, ν, d))`
  `= evenSign D₂ v₂ · 2√t₂ · Ŵ₂(μ, −d, ρ, a)`.
  For `D₂ = 1` this is a short parity sum; for `D₂ ∈ {−4, 8, −8}`, odd `ρ` vanishes by
  half-periodicity `ν ↦ ν + t₂`, and even `ρ = 2r` reduces to finite tables in `ℤ[ζ₈]` verified
  by pure kernel `decide`.

Sources: Bruinier–Ono, *Adv. Math.* 246 (2013), Prop. 3.2; Gross–Kohnen–Zagier, *Math. Ann.*
278 (1987), §I.2.
-/

open Complex TauCeti.Multiquadratic
open scoped Real

namespace TauTrack.ShimuraKohnen

/-! ## Odd-prime local intertwining -/

/-- Prime-discriminant form weight at an odd prime `p`: `(c/p)` if `p ∣ a`, else `(a/p)`. -/
def chiFormP (p : ℕ) (a c : ℤ) : ℤ :=
  if (p : ℤ) ∣ a then jacobiSym c p else jacobiSym a p

/-- Local `c`-Fourier transform at an odd prime `p` with twist `u` (`p ∤ u`). -/
noncomputable def whatP (p : ℕ) [NeZero p] (u a b d : ℤ) : ℂ :=
  ∑ c : ZMod p,
    if (p : ℤ) ∣ b ^ 2 - 4 * a * c.val then
      (chiFormP p a c.val : ℂ) * eRat p (u * c.val * d)
    else 0

theorem jacobiSym_eq_of_zmod_eq {p : ℕ} [Fact p.Prime] {x y : ℤ} (h : (x : ZMod p) = (y : ZMod p)) :
    jacobiSym x p = jacobiSym y p := by
  have hd : (p : ℤ) ∣ x - y := (ZMod.intCast_eq_intCast_iff_dvd_sub y x p).mp h.symm
  rw [jacobiSym.mod_left x p, jacobiSym.mod_left y p]
  congr 1
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)

theorem jacobiSym_sq_of_not_dvd {p : ℕ} [Fact p.Prime] {a : ℤ} (ha : ¬ ((p : ℤ) ∣ a)) :
    (jacobiSym a p : ℂ) ^ 2 = 1 := by
  have hp : p.Prime := Fact.out
  have hg : a.gcd p = 1 := by
    have hcop : Nat.Coprime a.natAbs p :=
      (hp.coprime_iff_not_dvd.mpr fun hd ↦ ha (Int.natCast_dvd.mpr hd)).symm
    exact hcop.gcd_eq_one
  exact_mod_cast jacobiSym.sq_one hg

/-- Evaluation of `whatP` when `p ∤ a`: the congruence `4ac ≡ b² (mod p)` has a unique root. -/
theorem whatP_of_not_dvd_a (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {a : ℤ} (ha : ¬ ((p : ℤ) ∣ a))
    (u b d : ℤ) :
    whatP p u a b d =
      (jacobiSym a p : ℂ) *
        eRat p (u * (((b : ZMod p) ^ 2 * (4 * (a : ZMod p))⁻¹).val : ℤ) * d) := by
  have hp_pr : p.Prime := Fact.out
  have h4a0 : (4 * (a : ZMod p)) ≠ 0 := by
    have ha0 : (a : ZMod p) ≠ 0 := fun h ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
    have h20 : (2 : ZMod p) ≠ 0 := fun h2 ↦
      hp ((Nat.prime_dvd_prime_iff_eq hp_pr Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)))
    rw [show (4 * (a : ZMod p)) = 2 * (2 * (a : ZMod p)) by ring]
    exact mul_ne_zero h20 (mul_ne_zero h20 ha0)
  let c0 : ZMod p := (b : ZMod p) ^ 2 * (4 * (a : ZMod p))⁻¹
  have hiff : ∀ c : ZMod p, (p : ℤ) ∣ b ^ 2 - 4 * a * c.val ↔ c = c0 := by
    intro c
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_eq_zero]
    constructor
    · intro h
      apply mul_right_cancel₀ h4a0
      simp only [c0]
      rw [mul_assoc ((b : ZMod p) ^ 2), inv_mul_cancel₀ h4a0, mul_one, h]
      ring
    · rintro rfl
      simp only [c0]
      rw [mul_comm (4 * (a : ZMod p)), mul_assoc, inv_mul_cancel₀ h4a0, mul_one]
  unfold whatP
  rw [Finset.sum_eq_single c0]
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ((hiff c0).mpr rfl) hn)]
    simp only [chiFormP, ha, ↓reduceIte]
    rfl
  · intro c _ hc
    exact ite_eq_right_iff.mpr fun hp' ↦ absurd ((hiff c).mp hp') hc
  · intro h
    exact absurd (Finset.mem_univ c0) h

/-- Evaluation of `whatP` when `p ∣ a`: only `p ∣ b` survives, giving `(ud/p) · g_p`. -/
theorem whatP_of_dvd_a (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {a : ℤ} (ha : (p : ℤ) ∣ a)
    (u b d : ℤ) :
    whatP p u a b d =
      if (p : ℤ) ∣ b then (jacobiSym (u * d) p : ℂ) * quadGaussP p else 0 := by
  have hp_pr : p.Prime := Fact.out
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp_pr)
  have hdvd_iff : ∀ c : ZMod p, (p : ℤ) ∣ b ^ 2 - 4 * a * c.val ↔ (p : ℤ) ∣ b := by
    intro c
    have h4ac : (p : ℤ) ∣ 4 * a * c.val := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 4) _
    rw [dvd_sub_left h4ac]
    exact ⟨fun h ↦ hpZ.dvd_of_dvd_pow h, fun h ↦ dvd_pow h two_ne_zero⟩
  unfold whatP
  by_cases hb : (p : ℤ) ∣ b
  · simp only [hb, ↓reduceIte, hdvd_iff, chiFormP, ha]
    have hmul : ∀ c : ZMod p, eRat p (u * c.val * d) = eRat p ((u * d) * c.val) := fun c ↦ by
      congr 1; ring
    simp_rw [hmul]
    exact quadGaussP_shift p hp (u * d)
  · simp only [hb, ↓reduceIte, hdvd_iff, Finset.sum_const_zero]

/-- **Odd-prime local Weil-representation intertwining identity** (Bruinier–Ono at `p`). -/
theorem whatP_fourier (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {u : ℤ} (hu : ¬ ((p : ℤ) ∣ u))
    (a d ρ : ℤ) :
    ∑ k : ZMod p, eRat p (u * ρ * k.val) * whatP p u a (2 * k.val) d =
      (jacobiSym u p : ℂ) * (oddConjSign p * (Real.sqrt p : ℂ)) * whatP p u (-d) ρ a := by
  have hp_pr : p.Prime := Fact.out
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp_pr)
  have hu0 : (u : ZMod p) ≠ 0 := fun h ↦ hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp h)
  have h20 : (2 : ZMod p) ≠ 0 := fun h2 ↦
    hp ((Nat.prime_dvd_prime_iff_eq hp_pr Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)))
  have h40 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero h20 h20
  have hu_sq : (jacobiSym u p : ℂ) ^ 2 = 1 := jacobiSym_sq_of_not_dvd hu
  have hm1_sq : (jacobiSym (-1) p : ℂ) ^ 2 = 1 := by
    refine jacobiSym_sq_of_not_dvd ?_
    intro h
    have := Int.le_of_dvd zero_lt_one (dvd_neg.mp h)
    have := hp_pr.two_le
    omega
  have hgg : oddConjSign p * (Real.sqrt p : ℂ) * quadGaussP p = (p : ℂ) := by
    rw [quadGaussP_eq p hp, oddConjSign]
    have hsq : ((Real.sqrt p : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
      rw [← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), ofReal_natCast]
    by_cases h1 : p % 4 = 1
    · simp only [h1, ↓reduceIte]
      linear_combination hsq
    · simp only [h1, ↓reduceIte]
      linear_combination (-((Real.sqrt p : ℂ) ^ 2)) * I_sq + hsq
  by_cases ha : (p : ℤ) ∣ a
  · -- Case `p ∣ a`: only `k = 0` survives in the sum.
    have hterm : ∀ k : ZMod p,
        eRat p (u * ρ * k.val) * whatP p u a (2 * k.val) d =
          if k = 0 then (jacobiSym (u * d) p : ℂ) * quadGaussP p else 0 := by
      intro k
      rw [whatP_of_dvd_a p hp ha]
      have h2k : (p : ℤ) ∣ 2 * (k.val : ℤ) ↔ k = 0 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, ZMod.natCast_zmod_val,
          mul_eq_zero, h20, false_or]
      by_cases hk : k = 0
      · subst hk
        simp [eRat_zero]
      · have h2kn : ¬ ((p : ℤ) ∣ 2 * (k.val : ℤ)) := h2k.not.mpr hk
        simp only [hk, h2kn, ↓reduceIte, mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ 0]
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases hd : (p : ℤ) ∣ d
    · have hnd : (p : ℤ) ∣ -d := dvd_neg.mpr hd
      rw [whatP_of_dvd_a p hp hnd]
      have hjd : jacobiSym (u * d) p = 0 := by
        rw [jacobiSym.mul_left, jacobiSym.mod_left d p, Int.emod_eq_zero_of_dvd hd,
          jacobiSym.zero_left hp_pr.one_lt, mul_zero]
      have hja : jacobiSym (u * a) p = 0 := by
        rw [jacobiSym.mul_left, jacobiSym.mod_left a p, Int.emod_eq_zero_of_dvd ha,
          jacobiSym.zero_left hp_pr.one_lt, mul_zero]
      simp [hjd, hja]
    · have hnd : ¬ ((p : ℤ) ∣ -d) := fun h ↦ hd (dvd_neg.mp h)
      rw [whatP_of_not_dvd_a p hp hnd]
      have he0 : eRat p (u * (((ρ : ZMod p) ^ 2 * (4 * ((-d : ℤ) : ZMod p))⁻¹).val : ℤ) * a) =
          1 := by
        obtain ⟨m, rfl⟩ := ha
        have h : u * (((ρ : ZMod p) ^ 2 * (4 * ((-d : ℤ) : ZMod p))⁻¹).val : ℤ) * ((p : ℤ) * m) =
            (p : ℤ) * (u * (((ρ : ZMod p) ^ 2 * (4 * ((-d : ℤ) : ZMod p))⁻¹).val : ℤ) * m) := by
          ring
        rw [h]
        exact eRat_mul_self hp_pr.ne_zero _
      rw [he0, mul_one, ← conj_quadGaussP_eq p hp, jacobiSym.mul_left,
        show (-d : ℤ) = (-1) * d by ring, jacobiSym.mul_left]
      push_cast
      linear_combination (-(jacobiSym u p : ℂ) * (jacobiSym d p : ℂ) * quadGaussP p) * hm1_sq
  · -- Case `p ∤ a`: `whatP` has a single term `eRat p (u * (2k)^2 * (4a)^{-1} * d)`.
    have ha0 : (a : ZMod p) ≠ 0 := fun h ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
    have ha_sq : (jacobiSym a p : ℂ) ^ 2 = 1 := jacobiSym_sq_of_not_dvd ha
    by_cases hd : (p : ℤ) ∣ d
    · -- Subcase `p ∤ a`, `p ∣ d`: linear sum in `k`.
      have hnd : (p : ℤ) ∣ -d := dvd_neg.mpr hd
      have hterm : ∀ k : ZMod p,
          eRat p (u * ρ * k.val) * whatP p u a (2 * k.val) d =
            (jacobiSym a p : ℂ) * eRat p ((u * ρ) * k.val) := by
        intro k
        rw [whatP_of_not_dvd_a p hp ha]
        have he1 : eRat p (u * ((((2 * (k.val : ℤ) : ℤ) : ZMod p) ^ 2 *
            (4 * (a : ZMod p))⁻¹).val : ℤ) * d) = 1 := by
          obtain ⟨m, rfl⟩ := hd
          have h : u * ((((2 * (k.val : ℤ) : ℤ) : ZMod p) ^ 2 *
              (4 * (a : ZMod p))⁻¹).val : ℤ) * ((p : ℤ) * m) =
              (p : ℤ) * (u * ((((2 * (k.val : ℤ) : ℤ) : ZMod p) ^ 2 *
                (4 * (a : ZMod p))⁻¹).val : ℤ) * m) := by ring
          rw [h]
          exact eRat_mul_self hp_pr.ne_zero _
        rw [he1, mul_one, mul_comm]
      simp_rw [hterm]
      rw [← Finset.mul_sum, sum_eRat_zmod (m := p) (u * ρ), whatP_of_dvd_a p hp hnd]
      have hup : (p : ℤ) ∣ u * ρ ↔ (p : ℤ) ∣ ρ :=
        ⟨fun h ↦ (hpZ.dvd_or_dvd h).resolve_left hu, fun h ↦ dvd_mul_of_dvd_right h u⟩
      by_cases hρ : (p : ℤ) ∣ ρ
      · simp only [hup.mpr hρ, hρ, ↓reduceIte, jacobiSym.mul_left, Int.cast_mul]
        linear_combination -(jacobiSym a p : ℂ) * (jacobiSym u p : ℂ) ^ 2 * hgg +
          (jacobiSym a p : ℂ) * (p : ℂ) * (-hu_sq)
      · simp only [hup.not.mpr hρ, hρ, ↓reduceIte, mul_zero]
    · -- Subcase `p ∤ a`, `p ∤ d`: complete the square via `sum_eRat_quad_prime`.
      have hnd : ¬ ((p : ℤ) ∣ -d) := fun h ↦ hd (dvd_neg.mp h)
      have hd0 : (d : ZMod p) ≠ 0 := fun h ↦ hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h)
      let A : ℤ := (((u : ZMod p) * (d : ZMod p) * (a : ZMod p)⁻¹).val : ℤ)
      have hA_zmod : (A : ZMod p) = (u : ZMod p) * (d : ZMod p) * (a : ZMod p)⁻¹ := by
        simp [A]
      have hA0 : (A : ZMod p) ≠ 0 := by
        rw [hA_zmod]
        exact mul_ne_zero (mul_ne_zero hu0 hd0) (inv_ne_zero ha0)
      have hA : ¬ ((p : ℤ) ∣ A) := fun h ↦ hA0 ((ZMod.intCast_zmod_eq_zero_iff_dvd A p).mpr h)
      have hterm : ∀ k : ZMod p,
          eRat p (u * ρ * k.val) * whatP p u a (2 * k.val) d =
            (jacobiSym a p : ℂ) * eRat p (A * (k.val : ℤ) ^ 2 + (u * ρ) * k.val) := by
        intro k
        rw [whatP_of_not_dvd_a p hp ha, mul_left_comm, ← eRat_add]
        congr 1
        refine eRat_congr hp_pr.ne_zero ?_
        simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
          ZMod.natCast_zmod_val, hA_zmod]
        have h4inv : (4 : ZMod p) * (4 * (a : ZMod p))⁻¹ = (a : ZMod p)⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ h40, one_mul]
        calc (u : ZMod p) * ρ * k + u * ((2 * k) ^ 2 * (4 * (a : ZMod p))⁻¹) * d
            = (u : ZMod p) * d * ((4 : ZMod p) * (4 * (a : ZMod p))⁻¹) * k ^ 2 +
                u * ρ * k := by ring
          _ = u * d * (a : ZMod p)⁻¹ * k ^ 2 + u * ρ * k := by rw [h4inv]
      simp_rw [hterm]
      rw [← Finset.mul_sum, sum_eRat_quad_prime p hp hA (u * ρ), whatP_of_not_dvd_a p hp hnd]
      have hjacA : jacobiSym A p = jacobiSym u p * jacobiSym d p * jacobiSym a p := by
        have h1 : jacobiSym (a * A) p = jacobiSym (u * d) p := by
          refine jacobiSym_eq_of_zmod_eq ?_
          simp only [Int.cast_mul, hA_zmod]
          rw [mul_comm (a : ZMod p), mul_assoc, inv_mul_cancel₀ ha0, mul_one]
        rw [jacobiSym.mul_left, jacobiSym.mul_left] at h1
        have ha_sqZ : jacobiSym a p * jacobiSym a p = 1 := by
          have := ha_sq
          exact_mod_cast (by linear_combination this : (jacobiSym a p : ℂ) * jacobiSym a p = 1)
        calc jacobiSym A p = (jacobiSym a p * jacobiSym a p) * jacobiSym A p := by
              rw [ha_sqZ, one_mul]
          _ = jacobiSym a p * (jacobiSym a p * jacobiSym A p) := by ring
          _ = jacobiSym a p * (jacobiSym u p * jacobiSym d p) := by rw [h1]
          _ = jacobiSym u p * jacobiSym d p * jacobiSym a p := by ring
      have hexp_eq : eRat p (-((u * ρ) ^ 2 * (((4 * A : ZMod p)⁻¹).val : ℤ))) =
          eRat p (u * (((ρ : ZMod p) ^ 2 * (4 * ((-d : ℤ) : ZMod p))⁻¹).val : ℤ) * a) := by
        refine eRat_congr hp_pr.ne_zero ?_
        simp only [Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
          ZMod.natCast_zmod_val, hA_zmod]
        have h4A : (4 * ((u : ZMod p) * d * (a : ZMod p)⁻¹))⁻¹ =
            (u : ZMod p)⁻¹ * (4 * (d : ZMod p))⁻¹ * a := by
          rw [show (4 * ((u : ZMod p) * d * (a : ZMod p)⁻¹)) =
            u * (4 * d) * (a : ZMod p)⁻¹ by ring, mul_inv, mul_inv, inv_inv]
        have hneg4d : (4 * -(d : ZMod p))⁻¹ = -(4 * (d : ZMod p))⁻¹ := by
          rw [mul_neg, inv_neg]
        rw [h4A, hneg4d]
        have hui : (u : ZMod p) * (u : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hu0
        linear_combination (-(u : ZMod p) * (ρ : ZMod p) ^ 2 * (4 * (d : ZMod p))⁻¹ * a) * hui
      have hjac_nd : jacobiSym (-d) p = jacobiSym (-1) p * jacobiSym d p := by
        rw [show (-d : ℤ) = (-1) * d by ring, jacobiSym.mul_left]
      rw [hjacA, hexp_eq, ← conj_quadGaussP_eq p hp, hjac_nd]
      simp only [Int.cast_mul]
      set E := eRat p (u * (((ρ : ZMod p) ^ 2 * (4 * ((-d : ℤ) : ZMod p))⁻¹).val : ℤ) * a)
      linear_combination (jacobiSym u p : ℂ) * (jacobiSym d p : ℂ) * quadGaussP p * E * ha_sq -
        (jacobiSym u p : ℂ) * (jacobiSym d p : ℂ) * quadGaussP p * E * hm1_sq

/-! ## 2-adic local intertwining (`D₂ ∈ {1, −4, 8, −8}`) -/

/-- Local 2-adic form character (`1` when `D₂ = 1`, else `χ_{D₂}(c)` if `2 ∣ a`, `χ_{D₂}(a)`
if `2 ∤ a`). -/
def chiForm2 (D2 a c : ℤ) : ℤ :=
  if D2 = 1 then 1
  else if (2 : ℤ) ∣ a then primeDiscriminantCharFun D2 c
  else primeDiscriminantCharFun D2 a

/-- Local `c`-Fourier transform at the 2-adic factor `D₂ ∈ {1, −4, 8, −8}` with odd twist `v₂`. -/
noncomputable def what2 (D2 v2 μ a b d : ℤ) [NeZero D2.natAbs] : ℂ :=
  ∑ c : ZMod D2.natAbs,
    if ((4 * D2.natAbs : ℕ) : ℤ) ∣ b ^ 2 - 4 * a * c.val + (D2.natAbs : ℤ) * v2 * μ then
      (chiForm2 D2 a c.val : ℂ) * eRat D2.natAbs (v2 * c.val * d)
    else 0

/-- The 2-adic root-number sign factor for `(D₂, v₂)`. -/
noncomputable def evenSign (D2 v2 : ℤ) : ℂ :=
  if D2 = 1 then 1
  else if D2 = -4 then -I
  else if D2 = 8 then (primeDiscriminantCharFun 8 v2 : ℂ)
  else (primeDiscriminantCharFun (-8) v2 : ℂ) * (-I)

/-! ### Case `D₂ = 1` (odd negative discriminants) -/

theorem what2_one (v2 : ℤ) (hv : v2 % 4 = 3) (μ : ℤ) (hμ : μ = 0 ∨ μ = 1) (a b d : ℤ) :
    what2 1 v2 μ a b d = if (2 : ℤ) ∣ b - μ then 1 else 0 := by
  unfold what2
  have huniv : (Finset.univ : Finset (ZMod (1 : ℤ).natAbs)) = {0} := by decide
  rw [huniv, Finset.sum_singleton]
  simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_mul, sub_zero, eRat_zero, mul_one,
    chiForm2, ↓reduceIte, Int.cast_one, Int.natAbs_one, Nat.cast_one, one_mul]
  have hiff : ((4 : ℕ) : ℤ) ∣ b ^ 2 + v2 * μ ↔ (2 : ℤ) ∣ b - μ := by
    have hb2 : b ^ 2 % 4 = if (2 : ℤ) ∣ b then 0 else 1 := by
      rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h2 : (2 : ℤ) ∣ k + k := ⟨k, by ring⟩
        simp only [h2, ↓reduceIte]
        have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
        rw [this]; omega
      · have h2 : ¬ ((2 : ℤ) ∣ 2 * k + 1) := by omega
        simp only [h2, ↓reduceIte]
        have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
        rw [this]; omega
    rcases hμ with rfl | rfl
    · simp only [mul_zero, add_zero, sub_zero, Nat.cast_ofNat]
      rw [Int.dvd_iff_emod_eq_zero, hb2]
      split_ifs with h <;> simp [h]
    · simp only [mul_one, Nat.cast_ofNat]
      rw [Int.dvd_iff_emod_eq_zero, Int.add_emod, hb2, hv]
      by_cases hb : (2 : ℤ) ∣ b
      · simp only [hb, ↓reduceIte]
        have hne : ¬ ((2 : ℤ) ∣ b - 1) := by omega
        simp [hne]
      · simp only [hb, ↓reduceIte]
        have h2 : (2 : ℤ) ∣ b - 1 := by omega
        simp [h2]
  simp only [hiff]

theorem what2_fourier_one {v2 : ℤ} (hv : v2 % 4 = 3) {μ : ℤ} (hμ : μ = 0 ∨ μ = 1) (a d ρ : ℤ) :
    ∑ ν : ZMod (2 * (1 : ℤ).natAbs),
        eRat (2 * (1 : ℤ).natAbs) (v2 * ρ * ν.val) *
          (what2 1 v2 0 a ν.val d + (1 - 2 * (μ : ℂ)) * what2 1 v2 1 a ν.val d) =
      evenSign 1 v2 * (2 * (Real.sqrt (1 : ℤ).natAbs : ℂ)) * what2 1 v2 μ (-d) ρ a := by
  simp only [Int.natAbs_one, Nat.cast_one, mul_one, ZMod.val]
  change ∑ ν : Fin 2, eRat 2 (v2 * ρ * ν.val) *
      (what2 1 v2 0 a ν.val d + (1 - 2 * (μ : ℂ)) * what2 1 v2 1 a ν.val d) =
    evenSign 1 v2 * (2 * (Real.sqrt 1 : ℂ)) * what2 1 v2 μ (-d) ρ a
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, eRat_zero, one_mul, Fin.val_one, Nat.cast_one,
    mul_one, what2_one v2 hv 0 (Or.inl rfl), what2_one v2 hv 1 (Or.inr rfl),
    what2_one v2 hv μ hμ, evenSign, ↓reduceIte, Real.sqrt_one, ofReal_one, mul_one, one_mul]
  have h20 : (2 : ℤ) ∣ (0 : ℤ) - 0 := dvd_zero 2
  have h21 : ¬ ((2 : ℤ) ∣ (0 : ℤ) - 1) := by omega
  have h10 : ¬ ((2 : ℤ) ∣ (1 : ℤ) - 0) := by omega
  have h11 : (2 : ℤ) ∣ (1 : ℤ) - 1 := by simp
  simp only [h20, h21, h10, h11, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
  have he : eRat 2 (v2 * ρ) = if (2 : ℤ) ∣ ρ then 1 else -1 := by
    by_cases hρ : (2 : ℤ) ∣ ρ
    · simp only [hρ, ↓reduceIte]
      exact (eRat_eq_one_iff two_pos _).mpr (dvd_mul_of_dvd_right hρ v2)
    · simp only [hρ, ↓reduceIte]
      have hodd : (v2 * ρ) % ((2 : ℕ) : ℤ) = 1 := by
        have hv2 : v2 % 2 = 1 := by omega
        have hρ2 : ρ % 2 = 1 := by omega
        change (v2 * ρ) % 2 = 1
        rw [Int.mul_emod, hv2, hρ2]
        norm_num
      have h1 : eRat 2 (v2 * ρ) = eRat 2 1 := by
        rw [← eRat_emod (by norm_num) (v2 * ρ), hodd]
      rw [h1, eRat]
      simp only [Int.cast_one, mul_one, Nat.cast_ofNat]
      rw [show 2 * (π : ℂ) * I / 2 = π * I by ring, Complex.exp_pi_mul_I]
  rw [he]
  rcases hμ with rfl | rfl <;> by_cases hρ : (2 : ℤ) ∣ ρ
  · simp [hρ]; norm_num
  · simp [hρ]
  · have hρ1 : ¬ ((2 : ℤ) ∣ ρ - 1) := by omega
    simp [hρ, hρ1]; norm_num
  · have hρ1 : (2 : ℤ) ∣ ρ - 1 := by omega
    simp [hρ, hρ1]

/-! ### Cases `D₂ ∈ {−4, 8, −8}` via `ℤ[ζ₈]` and kernel `decide` -/

/-- `ζ₈ = e(1/8) = exp(2πi/8)`. -/
noncomputable def z8 : ℂ := eRat 8 1

theorem z8_sq : z8 ^ 2 = I := by
  rw [z8, eRat_pow, one_mul, eRat]
  rw [show 2 * (π : ℂ) * I * (((2 : ℕ) : ℤ) : ℂ) / (8 : ℕ) = π / 2 * I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

theorem z8_pow_four : z8 ^ 4 = -1 := by
  calc z8 ^ 4 = (z8 ^ 2) ^ 2 := by ring
    _ = I ^ 2 := by rw [z8_sq]
    _ = -1 := I_sq

theorem z8_sub_z8_cube : z8 - z8 ^ 3 = (Real.sqrt 2 : ℂ) := by
  have hz : z8 = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I := by
    rw [z8, eRat]
    rw [show 2 * (π : ℂ) * I * (1 : ℤ) / (8 : ℕ) = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hz3 : z8 ^ 3 = z8 * I := by rw [← z8_sq]; ring
  rw [hz3, hz]
  push_cast
  linear_combination (-(Real.sqrt 2 : ℂ) / 2) * I_sq

theorem sqrt_eight_eq_z8 : (Real.sqrt 8 : ℂ) = 2 * (z8 - z8 ^ 3) := by
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
  rw [h8, ofReal_mul, ofReal_ofNat, ← z8_sub_z8_cube]

/-- `ℤ[ζ₈]` represented as 4-tuples `(x₀, x₁, x₂, x₃)` in the basis `{1, ζ₈, ζ₈², ζ₈³}`. -/
abbrev Z8 := ℤ × ℤ × ℤ × ℤ

/-- Additive embedding `ℤ[ζ₈] →+ ℂ`. -/
noncomputable def z8ToC : Z8 →+ ℂ where
  toFun p := (p.1 : ℂ) + (p.2.1 : ℂ) * z8 + (p.2.2.1 : ℂ) * z8 ^ 2 + (p.2.2.2 : ℂ) * z8 ^ 3
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring

/-- Power `ζ₈^k` in `Z8`. -/
def z8Pow (k : ℤ) : Z8 :=
  match (k % 8).toNat with
  | 0 => (1, 0, 0, 0)
  | 1 => (0, 1, 0, 0)
  | 2 => (0, 0, 1, 0)
  | 3 => (0, 0, 0, 1)
  | 4 => (-1, 0, 0, 0)
  | 5 => (0, -1, 0, 0)
  | 6 => (0, 0, -1, 0)
  | _ => (0, 0, 0, -1)

/-- Scalar multiplication `m • p` in `Z8`. -/
def z8Smul (m : ℤ) (p : Z8) : Z8 :=
  (m * p.1, m * p.2.1, m * p.2.2.1, m * p.2.2.2)

/-- Multiplication by `i = ζ₈²` in `Z8`. -/
def z8MulI (p : Z8) : Z8 :=
  (-p.2.2.1, -p.2.2.2, p.1, p.2.1)

/-- Multiplication by `√2 = ζ₈ − ζ₈³` in `Z8`. -/
def z8MulSqrt2 (p : Z8) : Z8 :=
  (p.2.1 - p.2.2.2, p.1 + p.2.2.1, p.2.1 + p.2.2.2, p.2.2.1 - p.1)

theorem z8ToC_smul (m : ℤ) (p : Z8) : z8ToC (z8Smul m p) = (m : ℂ) * z8ToC p := by
  simp only [z8ToC, z8Smul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_mul]
  ring

theorem z8ToC_mulI (p : Z8) : z8ToC (z8MulI p) = I * z8ToC p := by
  rw [← z8_sq]
  simp only [z8ToC, z8MulI, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_neg]
  linear_combination -((p.2.2.1 : ℂ) + p.2.2.2 * z8) * z8_pow_four

theorem z8ToC_mulSqrt2 (p : Z8) : z8ToC (z8MulSqrt2 p) = (Real.sqrt 2 : ℂ) * z8ToC p := by
  rw [← z8_sub_z8_cube]
  simp only [z8ToC, z8MulSqrt2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_sub, Int.cast_add]
  linear_combination ((p.2.1 : ℂ) - p.2.2.2 + p.2.2.1 * z8 + p.2.2.2 * z8 ^ 2) * z8_pow_four

theorem z8ToC_z8Pow (k : ℤ) : z8ToC (z8Pow k) = eRat 8 k := by
  have hmod : eRat 8 k = eRat 8 (k % 8) := (eRat_emod (by norm_num) k).symm
  have hnn : 0 ≤ k % 8 := Int.emod_nonneg k (by norm_num)
  have hlt : k % 8 < 8 := Int.emod_lt_of_pos k (by norm_num)
  have hpow : eRat 8 (k % 8) = z8 ^ (k % 8).toNat := by
    rw [z8, eRat_pow, one_mul, Int.toNat_of_nonneg hnn]
  rw [hmod, hpow, z8Pow]
  have hltN : (k % 8).toNat < 8 := by omega
  generalize (k % 8).toNat = r at hltN ⊢
  interval_cases r <;> simp only [z8ToC, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_zero,
    Int.cast_one, Int.cast_neg, zero_mul, one_mul, add_zero, zero_add, pow_zero, pow_one]
  · exact z8_pow_four.symm
  · linear_combination -z8 * z8_pow_four
  · linear_combination -z8 ^ 2 * z8_pow_four
  · linear_combination -z8 ^ 3 * z8_pow_four

theorem eRat_four_eq_z8 (k : ℤ) : eRat 4 k = eRat 8 (2 * k) := by
  unfold eRat
  congr 1
  push_cast
  ring

/-- Half-periodicity & parity of `what2` for `D₂ ∈ {−4, 8, −8}`: `what2` vanishes on odd `b` and
is `t₂`-periodic in `b`. -/
theorem what2_eq_zero_of_odd {D2 v2 μ a b d : ℤ} (hD2 : D2 = -4 ∨ D2 = 8 ∨ D2 = -8)
    (hb : ¬ ((2 : ℤ) ∣ b)) [NeZero D2.natAbs] : what2 D2 v2 μ a b d = 0 := by
  unfold what2
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hnot : ¬ (((4 * D2.natAbs : ℕ) : ℤ) ∣
      b ^ 2 - 4 * a * c.val + (D2.natAbs : ℤ) * v2 * μ) := by
    intro hd
    have h4 : (4 : ℤ) ∣ b ^ 2 - 4 * a * c.val + (D2.natAbs : ℤ) * v2 * μ := by
      refine dvd_trans ?_ hd
      rcases hD2 with rfl | rfl | rfl <;> norm_num
    have h4t : (4 : ℤ) ∣ (D2.natAbs : ℤ) := by
      rcases hD2 with rfl | rfl | rfl <;> norm_num
    have h4b2 : (4 : ℤ) ∣ b ^ 2 := by
      have h1 : (4 : ℤ) ∣ 4 * a * (c.val : ℤ) := ⟨a * c.val, by ring⟩
      have h2 : (4 : ℤ) ∣ (D2.natAbs : ℤ) * v2 * μ :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h4t _) _
      have h3 := dvd_sub (dvd_add h4 h1) h2
      have h3' : b ^ 2 - 4 * a * c.val + (D2.natAbs : ℤ) * v2 * μ + 4 * a * c.val -
          (D2.natAbs : ℤ) * v2 * μ = b ^ 2 := by ring
      rwa [h3'] at h3
    have h2b2 : (2 : ℤ) ∣ b ^ 2 := dvd_trans (by norm_num) h4b2
    exact hb (Int.prime_two.dvd_of_dvd_pow h2b2)
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

theorem what2_add_t2 {D2 v2 μ a b d : ℤ} (hD2 : D2 = -4 ∨ D2 = 8 ∨ D2 = -8) [NeZero D2.natAbs] :
    what2 D2 v2 μ a (b + D2.natAbs) d = what2 D2 v2 μ a b d := by
  by_cases hb : (2 : ℤ) ∣ b
  · obtain ⟨m, rfl⟩ := hb
    unfold what2
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hshift : ((4 * D2.natAbs : ℕ) : ℤ) ∣ (2 * m + D2.natAbs) ^ 2 - (2 * m) ^ 2 := by
      have h4t : (4 : ℤ) ∣ (D2.natAbs : ℤ) := by
        rcases hD2 with rfl | rfl | rfl <;> norm_num
      obtain ⟨q, hq⟩ := h4t
      refine ⟨m + q, ?_⟩
      rw [Nat.cast_mul, Nat.cast_ofNat, hq]
      ring
    have hiff : (((4 * D2.natAbs : ℕ) : ℤ) ∣
        (2 * m + D2.natAbs) ^ 2 - 4 * a * c.val + (D2.natAbs : ℤ) * v2 * μ) ↔
        (((4 * D2.natAbs : ℕ) : ℤ) ∣
        (2 * m) ^ 2 - 4 * a * c.val + (D2.natAbs : ℤ) * v2 * μ) := by
      constructor
      · intro h
        have h1 := dvd_sub h hshift
        have h1' : (2 * m + D2.natAbs) ^ 2 - 4 * a * c.val + (D2.natAbs : ℤ) * v2 * μ -
            ((2 * m + D2.natAbs) ^ 2 - (2 * m) ^ 2) =
            (2 * m) ^ 2 - 4 * a * c.val + (D2.natAbs : ℤ) * v2 * μ := by ring
        rwa [h1'] at h1
      · intro h
        have h1 := dvd_add h hshift
        have h1' : (2 * m) ^ 2 - 4 * a * c.val + (D2.natAbs : ℤ) * v2 * μ +
            ((2 * m + D2.natAbs) ^ 2 - (2 * m) ^ 2) =
            (2 * m + D2.natAbs) ^ 2 - 4 * a * c.val + (D2.natAbs : ℤ) * v2 * μ := by ring
        rwa [h1'] at h1
    simp only [hiff]
  · have hb' : ¬ ((2 : ℤ) ∣ b + D2.natAbs) := by
      have h2t : (2 : ℤ) ∣ (D2.natAbs : ℤ) := by
        rcases hD2 with rfl | rfl | rfl <;> norm_num
      intro h
      exact hb (by have := dvd_sub h h2t; simpa using this)
    rw [what2_eq_zero_of_odd hD2 hb, what2_eq_zero_of_odd hD2 hb']

/-- For `D₂ ∈ {−4, 8, −8}` and odd `ρ`, the LHS sum of `what2_fourier` vanishes by the shift
`ν ↦ ν + t₂`. -/
theorem what2_fourier_odd_rho {D2 v2 μ a d ρ : ℤ} (hD2 : D2 = -4 ∨ D2 = 8 ∨ D2 = -8)
    (hv : ¬ ((2 : ℤ) ∣ v2)) (hρ : ¬ ((2 : ℤ) ∣ ρ)) [NeZero D2.natAbs] :
    ∑ ν : ZMod (2 * D2.natAbs),
        eRat (2 * D2.natAbs) (v2 * ρ * ν.val) *
          (what2 D2 v2 0 a ν.val d + (1 - 2 * (μ : ℂ)) * what2 D2 v2 1 a ν.val d) = 0 := by
  set t2 : ℕ := D2.natAbs
  have ht2_pos : 0 < t2 := by rcases hD2 with rfl | rfl | rfl <;> decide
  have : NeZero (2 * t2) := ⟨by omega⟩
  set S := ∑ ν : ZMod (2 * t2), eRat (2 * t2) (v2 * ρ * ν.val) *
      (what2 D2 v2 0 a ν.val d + (1 - 2 * (μ : ℂ)) * what2 D2 v2 1 a ν.val d)
  have hshift : S = -S := by
    conv_lhs => rw [show S = ∑ ν : ZMod (2 * t2), _ from rfl,
      ← Equiv.sum_comp (Equiv.addRight (t2 : ZMod (2 * t2)))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    change eRat (2 * t2) (v2 * ρ * (ν + (t2 : ZMod (2 * t2))).val) *
        (what2 D2 v2 0 a (ν + (t2 : ZMod (2 * t2))).val d +
          (1 - 2 * (μ : ℂ)) * what2 D2 v2 1 a (ν + (t2 : ZMod (2 * t2))).val d) = _
    have he : eRat (2 * t2) (v2 * ρ * (ν + (t2 : ZMod (2 * t2))).val) =
        -eRat (2 * t2) (v2 * ρ * ν.val) := by
      have hcon : eRat (2 * t2) (v2 * ρ * (ν + (t2 : ZMod (2 * t2))).val) =
          eRat (2 * t2) (v2 * ρ * ν.val + v2 * ρ * t2) := by
        refine eRat_congr (NeZero.ne (2 * t2)) ?_
        push_cast
        simp [mul_add]
      rw [hcon, eRat_add]
      have hneg1 : eRat (2 * t2) (v2 * ρ * t2) = -1 := by
        have hodd : (v2 * ρ) % 2 = 1 := by
          have hv1 : v2 % 2 = 1 := by omega
          have hρ1 : ρ % 2 = 1 := by omega
          rw [Int.mul_emod, hv1, hρ1]
          norm_num
        have hdiv : v2 * ρ = 2 * ((v2 * ρ) / 2) + 1 := by omega
        have ht2C : (t2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht2_pos.ne'
        unfold eRat
        rw [show 2 * (π : ℂ) * I * ((v2 * ρ * (t2 : ℤ) : ℤ) : ℂ) / (2 * t2 : ℕ) =
            (((v2 * ρ) / 2 : ℤ) : ℂ) * (2 * π * I) + π * I by
          push_cast
          have hdivC : (v2 : ℂ) * ρ = 2 * (((v2 * ρ) / 2 : ℤ) : ℂ) + 1 := by exact_mod_cast hdiv
          rw [hdivC]
          field_simp [ht2C],
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
      rw [hneg1]
      ring
    have hw : ∀ μ' : ℤ, what2 D2 v2 μ' a (ν + (t2 : ZMod (2 * t2))).val d =
        what2 D2 v2 μ' a ν.val d := by
      intro μ'
      have hval : ((ν + (t2 : ZMod (2 * t2))).val : ℤ) = (ν.val : ℤ) + t2 ∨
          ((ν + (t2 : ZMod (2 * t2))).val : ℤ) = (ν.val : ℤ) + t2 - 2 * t2 := by
        have hlt := ZMod.val_lt ν
        have h1 : (ν + (t2 : ZMod (2 * t2))).val = (ν.val + t2) % (2 * t2) := by
          rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : t2 < 2 * t2)]
        rw [h1]
        by_cases hlt2 : ν.val + t2 < 2 * t2
        · left; rw [Nat.mod_eq_of_lt hlt2]; omega
        · right
          have hmod : (ν.val + t2) % (2 * t2) = ν.val + t2 - 2 * t2 := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod]; omega
      rcases hval with h | h
      · rw [h]; exact what2_add_t2 hD2
      · have h' : (ν.val : ℤ) + t2 - 2 * t2 + t2 = (ν.val : ℤ) := by ring
        rw [h, ← what2_add_t2 hD2 (b := (ν.val : ℤ) + t2 - 2 * t2), h']
    rw [he, hw 0, hw 1]
    ring
  linear_combination hshift / 2

/-- Pure integer-computable 2-adic character for `D₂ ∈ {−4, 8, −8}`. -/
def chiForm2Z (D2 a c : ℤ) : ℤ :=
  let n := if a % 2 = 0 then c else a
  if D2 = -4 then
    if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1
  else if D2 = 8 then
    if n % 2 = 0 then 0 else if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1
  else
    if n % 2 = 0 then 0 else if n % 8 = 1 ∨ n % 8 = 3 then 1 else -1

theorem chiForm2Z_val_eq {D2 : ℤ} (hD2 : D2 = -4 ∨ D2 = 8 ∨ D2 = -8) (n : ℤ) :
    (if D2 = -4 then
      if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1
    else if D2 = 8 then
      if n % 2 = 0 then 0 else if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1
    else
      if n % 2 = 0 then 0 else if n % 8 = 1 ∨ n % 8 = 3 then 1 else -1) =
    primeDiscriminantCharFun D2 n := by
  have hnn : 0 ≤ n % 8 := Int.emod_nonneg n (by norm_num)
  have hlt : n % 8 < 8 := Int.emod_lt_of_pos n (by norm_num)
  have h2 : n % 2 = (n % 8) % 2 := by omega
  have h4 : n % 4 = (n % 8) % 4 := by omega
  have h8 : n % 8 = (n % 8) % 8 := by omega
  rcases hD2 with rfl | rfl | rfl
  · simp only [↓reduceIte]
    rw [primeDiscriminantCharFun_neg_four, ← ZMod.intCast_mod n 4, Nat.cast_ofNat, h4, h2]
    generalize n % 8 = r at hnn hlt ⊢
    interval_cases r <;> decide
  · simp only [show (8 : ℤ) ≠ -4 by norm_num, ↓reduceIte]
    rw [primeDiscriminantCharFun_eight, ← ZMod.intCast_mod n 8, Nat.cast_ofNat, h2]
    generalize n % 8 = r at hnn hlt ⊢
    interval_cases r <;> decide
  · simp only [show (-8 : ℤ) ≠ -4 by norm_num, show (-8 : ℤ) ≠ 8 by norm_num, ↓reduceIte]
    rw [primeDiscriminantCharFun_neg_eight, ← ZMod.intCast_mod n 8, Nat.cast_ofNat, h2]
    generalize n % 8 = r at hnn hlt ⊢
    interval_cases r <;> decide

theorem chiForm2Z_eq {D2 : ℤ} (hD2 : D2 = -4 ∨ D2 = 8 ∨ D2 = -8) (a c : ℤ) :
    chiForm2Z D2 a c = chiForm2 D2 a c := by
  unfold chiForm2Z chiForm2
  have hne1 : D2 ≠ 1 := by rcases hD2 with rfl | rfl | rfl <;> norm_num
  simp only [hne1, ↓reduceIte]
  by_cases ha : (2 : ℤ) ∣ a
  · have ha' : a % 2 = 0 := Int.emod_eq_zero_of_dvd ha
    have hn : (if a % 2 = 0 then c else a) = c := ite_eq_left_iff.mpr fun h ↦ (h ha').elim
    simp only [ha, ↓reduceIte, hn]
    exact chiForm2Z_val_eq hD2 c
  · have ha' : a % 2 ≠ 0 := fun h ↦ ha (Int.dvd_of_emod_eq_zero h)
    have hn : (if a % 2 = 0 then c else a) = a := ite_eq_right_iff.mpr fun h ↦ (ha' h).elim
    simp only [ha, ↓reduceIte, hn]
    exact chiForm2Z_val_eq hD2 a

/-- Pure `Z8`-valued `what2` for `D₂ = −4` (`t₂ = 4`, `v₂ ≡ 1 mod 4`, `b = 2m`). -/
def whatM4Z (μ a m d : ℤ) : Z8 :=
  let term (c : ℤ) : Z8 :=
    if ((2 * m) ^ 2 - 4 * a * c + 4 * μ) % 16 = 0 then
      z8Smul (chiForm2Z (-4) a c) (z8Pow (2 * c * d))
    else (0, 0, 0, 0)
  term 0 + term 1 + term 2 + term 3

/-- Pure `Z8`-valued `what2` for `D₂ ∈ {8, −8}` (`t₂ = 8`, `v₂` odd, `b = 2m`). -/
def what8Z (D2 v2 μ a m d : ℤ) : Z8 :=
  let term (c : ℤ) : Z8 :=
    if ((2 * m) ^ 2 - 4 * a * c + 8 * v2 * μ) % 32 = 0 then
      z8Smul (chiForm2Z D2 a c) (z8Pow (v2 * c * d))
    else (0, 0, 0, 0)
  term 0 + term 1 + term 2 + term 3 + term 4 + term 5 + term 6 + term 7

/-- Explicit sum over `Fin 4` in `Z8` for kernel `decide`. -/
def sum4Z8 (f : Fin 4 → Z8) : Z8 := f 0 + f 1 + f 2 + f 3

/-- Explicit sum over `Fin 2` in `Z8` for kernel `decide`. -/
def sum2Z8 (f : Fin 2 → Z8) : Z8 := f 0 + f 1

/-- Check `D₂ = −4` (`t₂ = 4`, `v₂ ≡ 1 mod 4`, `ρ = 2r`). -/
def checkM4 (μ : Fin 2) (a d : Fin 4) (r : Fin 2) : Bool :=
  let lhs := z8Smul 2 (sum2Z8 fun m ↦
    let sgn : ℤ := if ((r : ℤ) * (m : ℤ)) % 2 = 0 then 1 else -1
    let w := whatM4Z 0 a m d + z8Smul (1 - 2 * (μ : ℤ)) (whatM4Z 1 a m d)
    z8Smul sgn w)
  let rhs := z8Smul (-4) (z8MulI (whatM4Z μ (-d) r a))
  lhs == rhs

theorem checkM4_all :
    ∀ μ : Fin 2, ∀ a d : Fin 4, ∀ r : Fin 2, checkM4 μ a d r = true := by
  decide

/-- Multiplication by `i^k` in `Z8`. -/
def z8MulPowI (k : ℤ) (p : Z8) : Z8 :=
  match (k % 4).toNat with
  | 0 => p
  | 1 => z8MulI p
  | 2 => z8Smul (-1) p
  | _ => z8Smul (-1) (z8MulI p)

theorem z8ToC_mulPowI (k : ℤ) (p : Z8) : z8ToC (z8MulPowI k p) = eRat 4 k * z8ToC p := by
  have hmod : eRat 4 k = eRat 4 (k % 4) := (eRat_emod (by norm_num) k).symm
  have hnn : 0 ≤ k % 4 := Int.emod_nonneg k (by norm_num)
  have hlt : k % 4 < 4 := Int.emod_lt_of_pos k (by norm_num)
  have hpow : eRat 4 (k % 4) = I ^ (k % 4).toNat := by
    rw [eRat_four_eq_z8, ← z8_sq, ← pow_mul, z8, eRat_pow, one_mul, Nat.cast_mul,
      Int.toNat_of_nonneg hnn]
    congr 1
  rw [hmod, hpow, z8MulPowI]
  have hltN : (k % 4).toNat < 4 := by omega
  generalize (k % 4).toNat = r at hltN ⊢
  interval_cases r
  · change z8ToC p = _; simp
  · change z8ToC (z8MulI p) = _; rw [pow_one, z8ToC_mulI]
  · change z8ToC (z8Smul (-1) p) = _; rw [I_sq, z8ToC_smul]; push_cast; ring
  · change z8ToC (z8Smul (-1) (z8MulI p)) = _
    rw [show (I : ℂ) ^ 3 = -I by linear_combination I * I_sq, z8ToC_smul, z8ToC_mulI]
    push_cast; ring

/-- Check `D₂ = 8` (`v₂ ∈ {3, 7}`) and `D₂ = −8` (`v₂ ∈ {1, 5}`) in `Z8`. -/
def check8 (D2 v2 : ℤ) (μ : Fin 2) (a d : Fin 8) (r : Fin 4) : Bool :=
  let lhs := z8Smul 2 (sum4Z8 fun m ↦
    let w := what8Z D2 v2 0 a m d + z8Smul (1 - 2 * (μ : ℤ)) (what8Z D2 v2 1 a m d)
    z8MulPowI (v2 * (r : ℤ) * (m : ℤ)) w)
  let base := z8Smul 4 (z8MulSqrt2 (what8Z D2 v2 μ (-d) r a))
  let sgn := primeDiscriminantCharFun D2 v2
  let rhs := if D2 = 8 then z8Smul sgn base else z8Smul (-sgn) (z8MulI base)
  lhs == rhs

theorem check8_pos_3_0 : ∀ a d : Fin 8, ∀ r : Fin 4, check8 8 3 0 a d r = true := by decide
theorem check8_pos_3_1 : ∀ a d : Fin 8, ∀ r : Fin 4, check8 8 3 1 a d r = true := by decide
theorem check8_pos_7_0 : ∀ a d : Fin 8, ∀ r : Fin 4, check8 8 7 0 a d r = true := by decide
theorem check8_pos_7_1 : ∀ a d : Fin 8, ∀ r : Fin 4, check8 8 7 1 a d r = true := by decide
theorem check8_neg_1_0 : ∀ a d : Fin 8, ∀ r : Fin 4, check8 (-8) 1 0 a d r = true := by decide
theorem check8_neg_1_1 : ∀ a d : Fin 8, ∀ r : Fin 4, check8 (-8) 1 1 a d r = true := by decide
theorem check8_neg_5_0 : ∀ a d : Fin 8, ∀ r : Fin 4, check8 (-8) 5 0 a d r = true := by decide
theorem check8_neg_5_1 : ∀ a d : Fin 8, ∀ r : Fin 4, check8 (-8) 5 1 a d r = true := by decide

private instance : NeZero (-4 : ℤ).natAbs := ⟨by decide⟩

theorem whatM4Z_toC {v2 : ℤ} (hv : v2 % 4 = 1) (μ a m d : ℤ) :
    z8ToC (whatM4Z μ a m d) = what2 (-4) v2 μ a (2 * m) d := by
  have hterm : ∀ c : ℤ,
      z8ToC (if ((2 * m) ^ 2 - 4 * a * c + 4 * μ) % 16 = 0 then
        z8Smul (chiForm2Z (-4) a c) (z8Pow (2 * c * d)) else (0, 0, 0, 0)) =
      if ((4 * (-4 : ℤ).natAbs : ℕ) : ℤ) ∣
          (2 * m) ^ 2 - 4 * a * c + ((-4 : ℤ).natAbs : ℤ) * v2 * μ then
        (chiForm2 (-4) a c : ℂ) * eRat (-4 : ℤ).natAbs (v2 * c * d) else 0 := fun c ↦ by
    have hna : (-4 : ℤ).natAbs = 4 := rfl
    rw [hna]
    have hcond : ((2 * m) ^ 2 - 4 * a * c + 4 * μ) % 16 = 0 ↔
        ((4 * 4 : ℕ) : ℤ) ∣ (2 * m) ^ 2 - 4 * a * c + ((4 : ℕ) : ℤ) * v2 * μ := by
      have hv4 : (4 : ℤ) ∣ v2 - 1 := by omega
      obtain ⟨k, hk⟩ := hv4
      have heq : (2 * m) ^ 2 - 4 * a * c + ((4 : ℕ) : ℤ) * v2 * μ =
          ((2 * m) ^ 2 - 4 * a * c + 4 * μ) + 16 * (k * μ) := by
        push_cast
        linear_combination 4 * μ * hk
      rw [heq, Int.dvd_iff_emod_eq_zero]
      omega
    split_ifs with h1 h2 h2
    · rw [z8ToC_smul, z8ToC_z8Pow, chiForm2Z_eq (Or.inl rfl),
        show 2 * c * d = 2 * (c * d) by ring, ← eRat_four_eq_z8]
      congr 1
      refine eRat_congr (by norm_num) ?_
      have hvZ : (v2 : ZMod 4) = 1 := by
        rw [← ZMod.intCast_mod v2 4, Nat.cast_ofNat, hv]; rfl
      simp [hvZ]
    · exact absurd (hcond.mp h1) h2
    · exact absurd (hcond.mpr h2) h1
    · simp [z8ToC]
  unfold whatM4Z what2
  have hsum4 : ∀ g : ℤ → ℂ,
      ∑ c : ZMod (-4 : ℤ).natAbs, g (c.val : ℤ) = g 0 + g 1 + g 2 + g 3 := fun g ↦ by
    change ∑ c : Fin 4, g (c.val : ℤ) = _
    rw [Fin.sum_univ_four]
    rfl
  rw [hsum4 (fun c ↦ if ((4 * (-4 : ℤ).natAbs : ℕ) : ℤ) ∣
      (2 * m) ^ 2 - 4 * a * c + ((-4 : ℤ).natAbs : ℤ) * v2 * μ then
    (chiForm2 (-4) a c : ℂ) * eRat (-4 : ℤ).natAbs (v2 * c * d) else 0)]
  simp only [map_add]
  rw [hterm 0, hterm 1, hterm 2, hterm 3]

theorem what8Z_toC {D2 : ℤ} (hD2 : D2 = 8 ∨ D2 = -8) (v2 μ a m d : ℤ) [NeZero D2.natAbs] :
    z8ToC (what8Z D2 v2 μ a m d) = what2 D2 v2 μ a (2 * m) d := by
  have hna : D2.natAbs = 8 := by rcases hD2 with rfl | rfl <;> rfl
  have hterm : ∀ c : ℤ,
      z8ToC (if ((2 * m) ^ 2 - 4 * a * c + 8 * v2 * μ) % 32 = 0 then
        z8Smul (chiForm2Z D2 a c) (z8Pow (v2 * c * d)) else (0, 0, 0, 0)) =
      if ((4 * D2.natAbs : ℕ) : ℤ) ∣
          (2 * m) ^ 2 - 4 * a * c + (D2.natAbs : ℤ) * v2 * μ then
        (chiForm2 D2 a c : ℂ) * eRat D2.natAbs (v2 * c * d) else 0 := fun c ↦ by
    rw [hna]
    have hcond : ((2 * m) ^ 2 - 4 * a * c + 8 * v2 * μ) % 32 = 0 ↔
        ((4 * 8 : ℕ) : ℤ) ∣ (2 * m) ^ 2 - 4 * a * c + ((8 : ℕ) : ℤ) * v2 * μ := by
      rw [Int.dvd_iff_emod_eq_zero]; rfl
    split_ifs with h1 h2 h2
    · rw [z8ToC_smul, z8ToC_z8Pow, chiForm2Z_eq (Or.inr hD2)]
    · exact absurd (hcond.mp h1) h2
    · exact absurd (hcond.mpr h2) h1
    · simp [z8ToC]
  have hsum8 : ∀ g : ℤ → ℂ,
      ∑ c : ZMod D2.natAbs, g (c.val : ℤ) =
        g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 := fun g ↦ by
    rcases hD2 with rfl | rfl <;>
    · change ∑ c : Fin 8, g (c.val : ℤ) = _
      rw [Fin.sum_univ_eight]
      rfl
  unfold what8Z what2
  rw [hsum8 (fun c ↦ if ((4 * D2.natAbs : ℕ) : ℤ) ∣
      (2 * m) ^ 2 - 4 * a * c + (D2.natAbs : ℤ) * v2 * μ then
    (chiForm2 D2 a c : ℂ) * eRat D2.natAbs (v2 * c * d) else 0)]
  simp only [map_add]
  rw [hterm 0, hterm 1, hterm 2, hterm 3, hterm 4, hterm 5, hterm 6, hterm 7]

/-- `whatM4Z` depends only on `a % 4`, `m % 2`, `d % 4`. -/
theorem whatM4Z_emod (μ a m d : ℤ) :
    whatM4Z μ a m d = whatM4Z μ (a % 4) (m % 2) (d % 4) := by
  have hcond : ∀ c : ℤ, ((2 * m) ^ 2 - 4 * a * c + 4 * μ) % 16 = 0 ↔
      ((2 * (m % 2)) ^ 2 - 4 * (a % 4) * c + 4 * μ) % 16 = 0 := fun c ↦ by
    have hm : m = 2 * (m / 2) + m % 2 := (Int.mul_ediv_add_emod m 2).symm
    have ha : a = 4 * (a / 4) + a % 4 := (Int.mul_ediv_add_emod a 4).symm
    have hdiff : (2 * m) ^ 2 - 4 * a * c + 4 * μ =
        ((2 * (m % 2)) ^ 2 - 4 * (a % 4) * c + 4 * μ) +
          16 * ((m / 2) ^ 2 + (m / 2) * (m % 2) - (a / 4) * c) := by
      conv_lhs => rw [hm, ha]
      ring
    rw [hdiff]; omega
  have hchi : ∀ c : ℤ, chiForm2Z (-4) a c = chiForm2Z (-4) (a % 4) c := fun c ↦ by
    unfold chiForm2Z
    have h2 : a % 2 = 0 ↔ (a % 4) % 2 = 0 := by omega
    have h4 : (a % 4) % 4 = a % 4 := by omega
    by_cases ha2 : a % 2 = 0
    · simp only [ha2, h2.mp ha2, ↓reduceIte]
    · simp only [ha2, h2.not.mp ha2, h4, ↓reduceIte]
  have hpow : ∀ c : ℤ, z8Pow (2 * c * d) = z8Pow (2 * c * (d % 4)) := fun c ↦ by
    unfold z8Pow
    have hd : d = 4 * (d / 4) + d % 4 := (Int.mul_ediv_add_emod d 4).symm
    have heq : (2 * c * d) % 8 = (2 * c * (d % 4)) % 8 := by
      conv_lhs => rw [hd]
      rw [show 2 * c * (4 * (d / 4) + d % 4) = 2 * c * (d % 4) + 8 * (c * (d / 4)) by ring]
      omega
    rw [heq]
  unfold whatM4Z
  simp only [hcond, hchi, hpow]

/-- `what8Z` depends only on `v₂ % 8`, `a % 8`, `m % 4`, `d % 8`. -/
theorem what8Z_emod (D2 v2 μ a m d : ℤ) :
    what8Z D2 v2 μ a m d = what8Z D2 (v2 % 8) μ (a % 8) (m % 4) (d % 8) := by
  have hcond : ∀ c : ℤ, ((2 * m) ^ 2 - 4 * a * c + 8 * v2 * μ) % 32 = 0 ↔
      ((2 * (m % 4)) ^ 2 - 4 * (a % 8) * c + 8 * (v2 % 8) * μ) % 32 = 0 := fun c ↦ by
    have hm : m = 4 * (m / 4) + m % 4 := (Int.mul_ediv_add_emod m 4).symm
    have ha : a = 8 * (a / 8) + a % 8 := (Int.mul_ediv_add_emod a 8).symm
    have hv : v2 = 8 * (v2 / 8) + v2 % 8 := (Int.mul_ediv_add_emod v2 8).symm
    have hdiff : (2 * m) ^ 2 - 4 * a * c + 8 * v2 * μ =
        ((2 * (m % 4)) ^ 2 - 4 * (a % 8) * c + 8 * (v2 % 8) * μ) +
          32 * (2 * (m / 4) ^ 2 + (m / 4) * (m % 4) - (a / 8) * c + 2 * (v2 / 8) * μ) := by
      conv_lhs => rw [hm, ha, hv]
      ring
    rw [hdiff]; omega
  have hchi : ∀ c : ℤ, chiForm2Z D2 a c = chiForm2Z D2 (a % 8) c := fun c ↦ by
    unfold chiForm2Z
    have h2 : a % 2 = 0 ↔ (a % 8) % 2 = 0 := by omega
    have h4 : (a % 8) % 4 = a % 4 := by omega
    have h8 : (a % 8) % 8 = a % 8 := by omega
    by_cases ha2 : a % 2 = 0
    · simp only [ha2, h2.mp ha2, ↓reduceIte]
    · simp only [ha2, h2.not.mp ha2, h4, h8, ↓reduceIte]
  have hpow : ∀ c : ℤ, z8Pow (v2 * c * d) = z8Pow ((v2 % 8) * c * (d % 8)) := fun c ↦ by
    unfold z8Pow
    have hv : v2 = 8 * (v2 / 8) + v2 % 8 := (Int.mul_ediv_add_emod v2 8).symm
    have hd : d = 8 * (d / 8) + d % 8 := (Int.mul_ediv_add_emod d 8).symm
    have heq : (v2 * c * d) % 8 = ((v2 % 8) * c * (d % 8)) % 8 := by
      conv_lhs => rw [hv, hd]
      rw [show (8 * (v2 / 8) + v2 % 8) * c * (8 * (d / 8) + d % 8) =
        (v2 % 8) * c * (d % 8) + 8 * ((v2 / 8) * c * (8 * (d / 8) + d % 8) +
          (v2 % 8) * c * (d / 8)) by ring]
      omega
    rw [heq]
  unfold what8Z
  simp only [hcond, hchi, hpow]

/-- Collapse a `ZMod 16` sum of an `8`-periodic function supported on even indices to twice a
`Fin 4` sum. -/
theorem sum_zmod16_even_periodic (v2 r : ℤ) (f : ℤ → ℂ)
    (hodd : ∀ k : ℤ, ¬ ((2 : ℤ) ∣ k) → f k = 0)
    (hper : ∀ b : ℤ, f (b + 8) = f b) :
    ∑ ν : ZMod 16, eRat 16 (v2 * (2 * r) * ν.val) * f ν.val =
      2 * ∑ m : Fin 4, eRat 4 (v2 * r * m) * f (2 * m) := by
  have hev : ∀ m : ℕ, eRat 16 (v2 * (2 * r) * (2 * m : ℕ)) = eRat 4 (v2 * r * m) := fun m ↦ by
    unfold eRat; congr 1; push_cast; ring
  have hsh : ∀ m : ℕ, eRat 16 (v2 * (2 * r) * ((2 * m + 8 : ℕ) : ℤ)) = eRat 4 (v2 * r * m) := by
    intro m
    rw [show v2 * (2 * r) * ((2 * m + 8 : ℕ) : ℤ) =
        v2 * (2 * r) * ((2 * m : ℕ) : ℤ) + ((16 : ℕ) : ℤ) * (v2 * r) by push_cast; ring,
      eRat_add_mul (by norm_num), hev]
  let g : Fin 16 → ℂ := fun ν ↦ eRat 16 (v2 * (2 * r) * ν.val) * f ν.val
  change ∑ ν : Fin 16, g ν = 2 * ∑ m : Fin 4, eRat 4 (v2 * r * m) * f (2 * m)
  have hsplit : ∑ ν : Fin 16, g ν =
      (g 0 + g 8) + (g 2 + g 10) + (g 4 + g 12) + (g 6 + g 14) +
      (g 1 + g 3 + g 5 + g 7 + g 9 + g 11 + g 13 + g 15) := by
    simp [Fin.sum_univ_succ]; ring
  have hg_odd : ∀ k : Fin 16, ¬ ((2 : ℤ) ∣ (k.val : ℤ)) → g k = 0 := fun k hk ↦ by
    simp only [g, hodd _ hk, mul_zero]
  have hg_pair : ∀ m : Fin 4, g ⟨2 * m.val, by omega⟩ + g ⟨2 * m.val + 8, by omega⟩ =
      2 * (eRat 4 (v2 * r * m) * f (2 * m)) := fun m ↦ by
    have hp : f ((2 * m.val + 8 : ℕ) : ℤ) = f (2 * m) := by
      have := hper (2 * (m.val : ℤ))
      push_cast at this ⊢
      exact this
    simp only [g]
    rw [hev m.val, hsh m.val, hp]
    push_cast
    ring
  rw [hsplit,
    hg_odd 1 (by decide), hg_odd 3 (by decide), hg_odd 5 (by decide), hg_odd 7 (by decide),
    hg_odd 9 (by decide), hg_odd 11 (by decide), hg_odd 13 (by decide), hg_odd 15 (by decide),
    Fin.sum_univ_four]
  have p0 := hg_pair 0; have p1 := hg_pair 1; have p2 := hg_pair 2; have p3 := hg_pair 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    show (3 : Fin 4).val = 3 from rfl] at p0 p1 p2 p3
  rw [show (0 : Fin 16) = ⟨2 * 0, by omega⟩ from rfl,
    show (8 : Fin 16) = ⟨2 * 0 + 8, by omega⟩ from rfl,
    show (2 : Fin 16) = ⟨2 * 1, by omega⟩ from rfl,
    show (10 : Fin 16) = ⟨2 * 1 + 8, by omega⟩ from rfl,
    show (4 : Fin 16) = ⟨2 * 2, by omega⟩ from rfl,
    show (12 : Fin 16) = ⟨2 * 2 + 8, by omega⟩ from rfl,
    show (6 : Fin 16) = ⟨2 * 3, by omega⟩ from rfl,
    show (14 : Fin 16) = ⟨2 * 3 + 8, by omega⟩ from rfl,
    p0, p1, p2, p3]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    show (3 : Fin 4).val = 3 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- **2-adic local Weil-representation intertwining identity** for all four valid cases
`(D₂, v₂) ∈ {(1, ≡3 mod 4), (−4, ≡1 mod 4), (8, ≡3 mod 4), (−8, ≡1 mod 4)}`. -/
theorem what2_fourier {D2 v2 μ : ℤ}
    (hD2 : (D2 = 1 ∧ v2 % 4 = 3) ∨ (D2 = -4 ∧ v2 % 4 = 1) ∨
      (D2 = 8 ∧ v2 % 4 = 3) ∨ (D2 = -8 ∧ v2 % 4 = 1))
    (hμ : μ = 0 ∨ μ = 1) (a d ρ : ℤ) [NeZero D2.natAbs] :
    ∑ ν : ZMod (2 * D2.natAbs),
        eRat (2 * D2.natAbs) (v2 * ρ * ν.val) *
          (what2 D2 v2 0 a ν.val d + (1 - 2 * (μ : ℂ)) * what2 D2 v2 1 a ν.val d) =
      evenSign D2 v2 * (2 * (Real.sqrt D2.natAbs : ℂ)) * what2 D2 v2 μ (-d) ρ a := by
  rcases hD2 with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩
  · exact what2_fourier_one hv hμ a d ρ
  · -- Case `D₂ = −4`, `v₂ ≡ 1 (mod 4)`.
    by_cases hρ : (2 : ℤ) ∣ ρ
    · obtain ⟨r, rfl⟩ := hρ
      have hLHS : ∑ ν : ZMod 8, eRat 8 (v2 * (2 * r) * ν.val) *
          (what2 (-4) v2 0 a ν.val d + (1 - 2 * (μ : ℂ)) * what2 (-4) v2 1 a ν.val d) =
          2 * ∑ m : Fin 2, (if (r * m : ℤ) % 2 = 0 then (1 : ℂ) else -1) *
            (what2 (-4) v2 0 a (2 * m) d + (1 - 2 * (μ : ℂ)) * what2 (-4) v2 1 a (2 * m) d) := by
        have hsum8 : ∀ g : ℤ → ℂ,
            ∑ ν : ZMod 8, g (ν.val : ℤ) =
              g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 := fun g ↦ by
          change ∑ ν : Fin 8, g (ν.val : ℤ) = _
          rw [Fin.sum_univ_eight]
          rfl
        rw [hsum8 (fun b ↦ eRat 8 (v2 * (2 * r) * b) *
            (what2 (-4) v2 0 a b d + (1 - 2 * (μ : ℂ)) * what2 (-4) v2 1 a b d)),
          Fin.sum_univ_two]
        have hodd1 : ¬ ((2 : ℤ) ∣ (1 : ℤ)) := by omega
        have hodd3 : ¬ ((2 : ℤ) ∣ (3 : ℤ)) := by omega
        have hodd5 : ¬ ((2 : ℤ) ∣ (5 : ℤ)) := by omega
        have hodd7 : ¬ ((2 : ℤ) ∣ (7 : ℤ)) := by omega
        have hw4 : ∀ μ' : ℤ, what2 (-4) v2 μ' a (4 : ℤ) d = what2 (-4) v2 μ' a 0 d := fun μ' ↦ by
          simpa using what2_add_t2 (D2 := -4) (Or.inl rfl) (v2 := v2) (μ := μ') (a := a) (b := 0)
            (d := d)
        have hw6 : ∀ μ' : ℤ, what2 (-4) v2 μ' a (6 : ℤ) d = what2 (-4) v2 μ' a 2 d := fun μ' ↦ by
          simpa using what2_add_t2 (D2 := -4) (Or.inl rfl) (v2 := v2) (μ := μ') (a := a) (b := 2)
            (d := d)
        have he4 : eRat 8 (v2 * (2 * r) * 4) = 1 := by
          rw [show v2 * (2 * r) * 4 = ((8 : ℕ) : ℤ) * (v2 * r) by push_cast; ring]
          exact eRat_mul_self (by norm_num) _
        have he26 : eRat 8 (v2 * (2 * r) * 6) = eRat 8 (v2 * (2 * r) * 2) := by
          rw [show v2 * (2 * r) * 6 = v2 * (2 * r) * 2 + ((8 : ℕ) : ℤ) * (v2 * r) by
            push_cast; ring]
          exact eRat_add_mul (by norm_num) _ _
        have he2 : eRat 8 (v2 * (2 * r) * 2) = if r % 2 = 0 then 1 else -1 := by
          rw [show v2 * (2 * r) * 2 = 4 * (v2 * r) by ring]
          by_cases hr2 : r % 2 = 0
          · simp only [hr2, ↓reduceIte]
            refine (eRat_eq_one_iff (by norm_num) _).mpr ⟨v2 * (r / 2), ?_⟩
            have hr : r = 2 * (r / 2) := by omega
            rw [Nat.cast_ofNat]
            linear_combination 4 * v2 * hr
          · simp only [hr2, ↓reduceIte]
            have hvr : (v2 * r) % 2 = 1 := by
              have hv2 : v2 % 2 = 1 := by omega
              have hr1 : r % 2 = 1 := by omega
              rw [Int.mul_emod, hv2, hr1]
              norm_num
            have hmod : (4 * (v2 * r)) % ((8 : ℕ) : ℤ) = 4 := by
              change (4 * (v2 * r)) % 8 = 4
              omega
            rw [← eRat_emod (by norm_num), hmod, ← z8ToC_z8Pow]
            simp [z8Pow, z8ToC]
        simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
          what2_eq_zero_of_odd (Or.inl rfl) hodd1, what2_eq_zero_of_odd (Or.inl rfl) hodd3,
          what2_eq_zero_of_odd (Or.inl rfl) hodd5, what2_eq_zero_of_odd (Or.inl rfl) hodd7,
          hw4 0, hw4 1, hw6 0, hw6 1, he4, he26, he2,
          mul_zero, eRat_zero, add_zero, mul_one, Int.zero_emod, ↓reduceIte]
        ring
      change ∑ ν : ZMod 8, eRat 8 (v2 * (2 * r) * ν.val) * _ =
        evenSign (-4) v2 * (2 * (Real.sqrt 4 : ℂ)) * what2 (-4) v2 μ (-d) (2 * r) a
      rw [hLHS]
      simp_rw [← whatM4Z_toC hv]
      have hsqrt4 : (Real.sqrt 4 : ℂ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two, ofReal_ofNat]
      have hevS : evenSign (-4) v2 = -I := by
        unfold evenSign; norm_num
      rw [hevS, hsqrt4]
      let μF : Fin 2 := ⟨μ.toNat, by rcases hμ with rfl | rfl <;> norm_num⟩
      let aF : Fin 4 := ⟨(a % 4).toNat, by
        have := Int.emod_nonneg a (by norm_num : (4 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 4); omega⟩
      let dF : Fin 4 := ⟨(d % 4).toNat, by
        have := Int.emod_nonneg d (by norm_num : (4 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos d (by norm_num : (0 : ℤ) < 4); omega⟩
      let rF : Fin 2 := ⟨(r % 2).toNat, by
        have := Int.emod_nonneg r (by norm_num : (2 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos r (by norm_num : (0 : ℤ) < 2); omega⟩
      have hC := congrArg z8ToC (beq_iff_eq.mp (checkM4_all μF aF dF rF))
      have hμ_eq : (μF : ℤ) = μ := by rcases hμ with rfl | rfl <;> rfl
      have ha_eq : (aF : ℤ) = a % 4 := Int.toNat_of_nonneg (Int.emod_nonneg a (by norm_num))
      have hd_eq : (dF : ℤ) = d % 4 := Int.toNat_of_nonneg (Int.emod_nonneg d (by norm_num))
      have hr_eq : (rF : ℤ) = r % 2 := Int.toNat_of_nonneg (Int.emod_nonneg r (by norm_num))
      have hnegd : (-d) % 4 = (-(d % 4)) % 4 := by omega
      have hwhat_l : ∀ (μ' : ℤ) (m : Fin 2), whatM4Z μ' aF m dF = whatM4Z μ' a m d := fun μ' m ↦ by
        rw [ha_eq, hd_eq, whatM4Z_emod μ' a m d, whatM4Z_emod μ' (a % 4) m (d % 4)]
        simp
      have hwhat_r : whatM4Z μ (-dF) rF aF = whatM4Z μ (-d) r a := by
        rw [ha_eq, hd_eq, hr_eq, whatM4Z_emod μ (-d) r a,
          whatM4Z_emod μ (-(d % 4)) (r % 2) (a % 4), hnegd]
        simp
      simp only [sum2Z8, z8ToC_smul, map_add, z8ToC_mulI, hwhat_l, hμ_eq, hwhat_r] at hC
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
        Int.zero_emod, ↓reduceIte] at hC ⊢
      have hr_iff : (rF : ℤ) % 2 = 0 ↔ r % 2 = 0 := by rw [hr_eq]; omega
      simp only [hr_iff] at hC
      by_cases hr2 : r % 2 = 0
      · simp only [hr2, ↓reduceIte, Int.cast_one, Int.cast_ofNat, Int.cast_neg, Int.cast_sub,
          Int.cast_mul] at hC ⊢
        linear_combination hC
      · simp only [hr2, ↓reduceIte, Int.cast_one, Int.cast_ofNat, Int.cast_neg, Int.cast_sub,
          Int.cast_mul] at hC ⊢
        linear_combination hC
    · rw [what2_fourier_odd_rho (Or.inl rfl) (by omega) hρ,
        what2_eq_zero_of_odd (Or.inl rfl) hρ, mul_zero]
  · -- Case `D₂ = 8`, `v₂ ≡ 3 (mod 4)` (so `v₂ % 8 ∈ {3, 7}`).
    by_cases hρ : (2 : ℤ) ∣ ρ
    · obtain ⟨r, rfl⟩ := hρ
      have hLHS : ∑ ν : ZMod 16, eRat 16 (v2 * (2 * r) * ν.val) *
          (what2 8 v2 0 a ν.val d + (1 - 2 * (μ : ℂ)) * what2 8 v2 1 a ν.val d) =
          2 * ∑ m : Fin 4, eRat 4 (v2 * r * m) *
            (what2 8 v2 0 a (2 * m) d + (1 - 2 * (μ : ℂ)) * what2 8 v2 1 a (2 * m) d) :=
        sum_zmod16_even_periodic v2 r
          (fun b ↦ what2 8 v2 0 a b d + (1 - 2 * (μ : ℂ)) * what2 8 v2 1 a b d)
          (fun k hk ↦ by
            rw [what2_eq_zero_of_odd (Or.inr (Or.inl rfl)) hk,
              what2_eq_zero_of_odd (Or.inr (Or.inl rfl)) hk]; ring)
          (fun b ↦ by
            have h0 := what2_add_t2 (D2 := 8) (Or.inr (Or.inl rfl)) (v2 := v2) (μ := 0) (a := a)
              (b := b) (d := d)
            have h1 := what2_add_t2 (D2 := 8) (Or.inr (Or.inl rfl)) (v2 := v2) (μ := 1) (a := a)
              (b := b) (d := d)
            simpa using congrArg₂ (fun x y ↦ x + (1 - 2 * (μ : ℂ)) * y) h0 h1)
      change ∑ ν : ZMod 16, eRat 16 (v2 * (2 * r) * ν.val) * _ =
        evenSign 8 v2 * (2 * (Real.sqrt 8 : ℂ)) * what2 8 v2 μ (-d) (2 * r) a
      have hevS : evenSign 8 v2 = (primeDiscriminantCharFun 8 v2 : ℂ) := by
        unfold evenSign; norm_num
      rw [hLHS, hevS, sqrt_eight_eq_z8, z8_sub_z8_cube]
      simp_rw [← what8Z_toC (Or.inl rfl) v2]
      let aF : Fin 8 := ⟨(a % 8).toNat, by
        have := Int.emod_nonneg a (by norm_num : (8 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 8); omega⟩
      let dF : Fin 8 := ⟨(d % 8).toNat, by
        have := Int.emod_nonneg d (by norm_num : (8 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos d (by norm_num : (0 : ℤ) < 8); omega⟩
      let rF : Fin 4 := ⟨(r % 4).toNat, by
        have := Int.emod_nonneg r (by norm_num : (4 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos r (by norm_num : (0 : ℤ) < 4); omega⟩
      have ha_eq : (aF : ℤ) = a % 8 := Int.toNat_of_nonneg (Int.emod_nonneg a (by norm_num))
      have hd_eq : (dF : ℤ) = d % 8 := Int.toNat_of_nonneg (Int.emod_nonneg d (by norm_num))
      have hr_eq : (rF : ℤ) = r % 4 := Int.toNat_of_nonneg (Int.emod_nonneg r (by norm_num))
      have hv8 : v2 % 8 = 3 ∨ v2 % 8 = 7 := by omega
      have hchi8 : primeDiscriminantCharFun 8 v2 = primeDiscriminantCharFun 8 (v2 % 8) := by
        rw [primeDiscriminantCharFun_eight, primeDiscriminantCharFun_eight, ← ZMod.intCast_mod v2 8,
          Nat.cast_ofNat]
      have hnegd : (-d) % 8 = (-(d % 8)) % 8 := by omega
      have hchk : ∃ (v0 : ℤ) (μF : Fin 2), v2 % 8 = v0 ∧ (μF : ℤ) = μ ∧
          check8 8 v0 μF aF dF rF = true := by
        rcases hv8 with hv3 | hv7 <;> rcases hμ with rfl | rfl
        · exact ⟨3, 0, hv3, rfl, check8_pos_3_0 aF dF rF⟩
        · exact ⟨3, 1, hv3, rfl, check8_pos_3_1 aF dF rF⟩
        · exact ⟨7, 0, hv7, rfl, check8_pos_7_0 aF dF rF⟩
        · exact ⟨7, 1, hv7, rfl, check8_pos_7_1 aF dF rF⟩
      obtain ⟨v0, μF, hv0, hμF, hchk⟩ := hchk
      have hC := congrArg z8ToC (beq_iff_eq.mp hchk)
      have hv0_mod : v0 % 8 = v0 := by rw [← hv0]; omega
      have hwhat_l : ∀ (μ' : ℤ) (m : Fin 4),
          what8Z 8 v0 μ' aF m dF = what8Z 8 v2 μ' a m d := fun μ' m ↦ by
        rw [ha_eq, hd_eq, what8Z_emod 8 v2 μ' a m d,
          what8Z_emod 8 v0 μ' (a % 8) m (d % 8), hv0, hv0_mod]
        simp
      have hwhat_r : what8Z 8 v0 μ (-dF) rF aF = what8Z 8 v2 μ (-d) r a := by
        rw [ha_eq, hd_eq, hr_eq, what8Z_emod 8 v2 μ (-d) r a,
          what8Z_emod 8 v0 μ (-(d % 8)) (r % 4) (a % 8), hv0, hv0_mod, hnegd]
        simp
      have he4 : ∀ m : Fin 4, eRat 4 (v0 * (rF : ℤ) * (m : ℤ)) =
          eRat 4 (v2 * r * (m : ℤ)) := fun m ↦ by
        refine eRat_congr (by norm_num) ?_
        have hvr : (v0 : ZMod 4) = (v2 : ZMod 4) := by
          rw [← hv0]
          exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 4).mpr ⟨2 * (v2 / 8), by omega⟩
        have hrr : ((rF : ℕ) : ZMod 4) = (r : ZMod 4) := by
          rw [← Int.cast_natCast, hr_eq]
          exact ZMod.intCast_mod r 4
        simp [hvr, hrr]
      simp only [↓reduceIte, sum4Z8, z8ToC_smul, map_add, z8ToC_mulPowI, z8ToC_mulSqrt2,
        hwhat_l, hμF, hwhat_r, he4] at hC
      rw [Fin.sum_univ_four, hchi8, hv0]
      push_cast at hC ⊢
      linear_combination hC
    · rw [what2_fourier_odd_rho (Or.inr (Or.inl rfl)) (by omega) hρ,
        what2_eq_zero_of_odd (Or.inr (Or.inl rfl)) hρ, mul_zero]
  · -- Case `D₂ = −8`, `v₂ ≡ 1 (mod 4)` (so `v₂ % 8 ∈ {1, 5}`).
    by_cases hρ : (2 : ℤ) ∣ ρ
    · obtain ⟨r, rfl⟩ := hρ
      have hLHS : ∑ ν : ZMod 16, eRat 16 (v2 * (2 * r) * ν.val) *
          (what2 (-8) v2 0 a ν.val d + (1 - 2 * (μ : ℂ)) * what2 (-8) v2 1 a ν.val d) =
          2 * ∑ m : Fin 4, eRat 4 (v2 * r * m) *
            (what2 (-8) v2 0 a (2 * m) d + (1 - 2 * (μ : ℂ)) * what2 (-8) v2 1 a (2 * m) d) :=
        sum_zmod16_even_periodic v2 r
          (fun b ↦ what2 (-8) v2 0 a b d + (1 - 2 * (μ : ℂ)) * what2 (-8) v2 1 a b d)
          (fun k hk ↦ by
            rw [what2_eq_zero_of_odd (Or.inr (Or.inr rfl)) hk,
              what2_eq_zero_of_odd (Or.inr (Or.inr rfl)) hk]; ring)
          (fun b ↦ by
            have h0 := what2_add_t2 (D2 := -8) (Or.inr (Or.inr rfl)) (v2 := v2) (μ := 0) (a := a)
              (b := b) (d := d)
            have h1 := what2_add_t2 (D2 := -8) (Or.inr (Or.inr rfl)) (v2 := v2) (μ := 1) (a := a)
              (b := b) (d := d)
            simpa using congrArg₂ (fun x y ↦ x + (1 - 2 * (μ : ℂ)) * y) h0 h1)
      change ∑ ν : ZMod 16, eRat 16 (v2 * (2 * r) * ν.val) * _ =
        evenSign (-8) v2 * (2 * (Real.sqrt 8 : ℂ)) * what2 (-8) v2 μ (-d) (2 * r) a
      have hevS : evenSign (-8) v2 = (primeDiscriminantCharFun (-8) v2 : ℂ) * (-I) := by
        unfold evenSign; norm_num
      rw [hLHS, hevS, sqrt_eight_eq_z8, z8_sub_z8_cube]
      simp_rw [← what8Z_toC (Or.inr rfl) v2]
      let aF : Fin 8 := ⟨(a % 8).toNat, by
        have := Int.emod_nonneg a (by norm_num : (8 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 8); omega⟩
      let dF : Fin 8 := ⟨(d % 8).toNat, by
        have := Int.emod_nonneg d (by norm_num : (8 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos d (by norm_num : (0 : ℤ) < 8); omega⟩
      let rF : Fin 4 := ⟨(r % 4).toNat, by
        have := Int.emod_nonneg r (by norm_num : (4 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos r (by norm_num : (0 : ℤ) < 4); omega⟩
      have ha_eq : (aF : ℤ) = a % 8 := Int.toNat_of_nonneg (Int.emod_nonneg a (by norm_num))
      have hd_eq : (dF : ℤ) = d % 8 := Int.toNat_of_nonneg (Int.emod_nonneg d (by norm_num))
      have hr_eq : (rF : ℤ) = r % 4 := Int.toNat_of_nonneg (Int.emod_nonneg r (by norm_num))
      have hv8 : v2 % 8 = 1 ∨ v2 % 8 = 5 := by omega
      have hchi8 : primeDiscriminantCharFun (-8) v2 =
          primeDiscriminantCharFun (-8) (v2 % 8) := by
        rw [primeDiscriminantCharFun_neg_eight, primeDiscriminantCharFun_neg_eight,
          ← ZMod.intCast_mod v2 8, Nat.cast_ofNat]
      have hnegd : (-d) % 8 = (-(d % 8)) % 8 := by omega
      have hchk : ∃ (v0 : ℤ) (μF : Fin 2), v2 % 8 = v0 ∧ (μF : ℤ) = μ ∧
          check8 (-8) v0 μF aF dF rF = true := by
        rcases hv8 with hv1 | hv5 <;> rcases hμ with rfl | rfl
        · exact ⟨1, 0, hv1, rfl, check8_neg_1_0 aF dF rF⟩
        · exact ⟨1, 1, hv1, rfl, check8_neg_1_1 aF dF rF⟩
        · exact ⟨5, 0, hv5, rfl, check8_neg_5_0 aF dF rF⟩
        · exact ⟨5, 1, hv5, rfl, check8_neg_5_1 aF dF rF⟩
      obtain ⟨v0, μF, hv0, hμF, hchk⟩ := hchk
      have hC := congrArg z8ToC (beq_iff_eq.mp hchk)
      have hv0_mod : v0 % 8 = v0 := by rw [← hv0]; omega
      have hwhat_l : ∀ (μ' : ℤ) (m : Fin 4),
          what8Z (-8) v0 μ' aF m dF = what8Z (-8) v2 μ' a m d := fun μ' m ↦ by
        rw [ha_eq, hd_eq, what8Z_emod (-8) v2 μ' a m d,
          what8Z_emod (-8) v0 μ' (a % 8) m (d % 8), hv0, hv0_mod]
        simp
      have hwhat_r : what8Z (-8) v0 μ (-dF) rF aF = what8Z (-8) v2 μ (-d) r a := by
        rw [ha_eq, hd_eq, hr_eq, what8Z_emod (-8) v2 μ (-d) r a,
          what8Z_emod (-8) v0 μ (-(d % 8)) (r % 4) (a % 8), hv0, hv0_mod, hnegd]
        simp
      have he4 : ∀ m : Fin 4, eRat 4 (v0 * (rF : ℤ) * (m : ℤ)) =
          eRat 4 (v2 * r * (m : ℤ)) := fun m ↦ by
        refine eRat_congr (by norm_num) ?_
        have hvr : (v0 : ZMod 4) = (v2 : ZMod 4) := by
          rw [← hv0]
          exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 4).mpr ⟨2 * (v2 / 8), by omega⟩
        have hrr : ((rF : ℕ) : ZMod 4) = (r : ZMod 4) := by
          rw [← Int.cast_natCast, hr_eq]
          exact ZMod.intCast_mod r 4
        simp [hvr, hrr]
      simp only [show (-8 : ℤ) ≠ 8 by norm_num, ↓reduceIte, sum4Z8, z8ToC_smul, map_add,
        z8ToC_mulPowI, z8ToC_mulSqrt2, z8ToC_mulI, hwhat_l, hμF, hwhat_r, he4] at hC
      rw [Fin.sum_univ_four, hchi8, hv0]
      push_cast at hC ⊢
      linear_combination hC
    · rw [what2_fourier_odd_rho (Or.inr (Or.inr rfl)) (by omega) hρ,
        what2_eq_zero_of_odd (Or.inr (Or.inr rfl)) hρ, mul_zero]

end TauTrack.ShimuraKohnen
