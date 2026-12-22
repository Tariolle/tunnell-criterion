
import TauTrack.S56.EulerCoeffCurve
import TauTrack.GrossZagier.TunnellCongruentNumber
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Additive

set_option maxHeartbeats 1600000


/-!
For squarefree `n`, the coefficients of the `L`-function of `E_n : y² = x³ − n²x` at the powers of
`2` vanish: `L(E_n)(2^{e+1}) = 0` (`LFunction_congruentCurve_two_pow_succ`).

For odd `n` the discriminant `Δ = 2⁶n⁶` is not divisible by `2¹²`, and S56's additive-reduction
lemma applies. For even `n = 2m` it is `2¹²m⁶`, and minimality at `2` needs an argument. Step 11 of
Tate's algorithm (TauCeti's `exists_variableChange_pow_dvd_a₁_a₂_a₃_a₄_a₆_of_not_isMinimal`) says
that a non-minimal equation can be translated over `ℤ₂` to one with `2ⁱ ∣ aᵢ`. For
`y² = x³ − 4m²x` the translate by `(r, s, t)` has `a₂ = 3r − s²`, `a₃ = 2t`,
`a₄ = −4m² + 3r² − 2st`; read modulo `8`, `4 ∣ a₂`, `8 ∣ a₃` and `16 ∣ a₄` have no common solution
when `m` is odd (`not_tate_step_eleven_mod_eight`). So `y² = x³ − 4m²x` is minimal at `2`
(`isMinimal_congruentCurveInt_two_mul`), its reduction is additive, and its local factor is `1`.

* `WeierstrassCurve.localPolynomial_baseChange_eq_one_of_isMinimal`: a minimal equation over a
  discrete valuation ring with `ϖ ∣ Δ`, `ϖ ∣ c₄` has local polynomial `1`.
* `WeierstrassCurve.LFunction_baseChange_prime_pow_succ_of_isMinimal`: the coefficients of the
  `L`-function at the powers of such a prime vanish.
* `TauTrack.CentralValue32.isMinimal_congruentCurveInt_two_mul`: `y² = x³ − 4m²x`, `m` odd, is
  minimal at `2`.
* `TauTrack.CentralValue32.LFunction_congruentCurve_two_pow_succ`: `L(E_n)(2^{e+1}) = 0` for every
  squarefree `n ≥ 1`.
-/

open IsDedekindDomain NumberField IsLocalRing Polynomial
open Rat.HeightOneSpectrum

namespace WeierstrassCurve

section DVR

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (ResidueField R)] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **A minimal equation over `R` with `ϖ ∣ Δ` and `ϖ ∣ c₄` has local polynomial `1`**
(its reduction is additive). -/
theorem localPolynomial_baseChange_eq_one_of_isMinimal (W : WeierstrassCurve R) {ϖ : R}
    (hϖ : Irreducible ϖ) (hΔ0 : W.Δ ≠ 0) (hmin : IsMinimal R (W.baseChange K))
    (hΔ : ϖ ∣ W.Δ) (hc₄ : ϖ ∣ W.c₄) :
    (W.baseChange K).localPolynomial R = 1 := by
  have hell : (W.baseChange K).IsElliptic := by
    rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hΔ0
  have hval (r : R) (hr : ϖ ∣ r) :
      IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
        (algebraMap R K r) < 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
    show r ∈ IsLocalRing.maximalIdeal R
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
    exact hr
  refine localPolynomial_eq_one_of_hasAdditiveReduction R _ ⟨?_, ?_⟩
  · rw [WeierstrassCurve.baseChange, map_Δ]
    exact hval _ hΔ
  · rw [WeierstrassCurve.baseChange, map_c₄]
    exact hval _ hc₄

end DVR

section Rat

/-- The algebra structure `ℚ → ℚ_v` of Mathlib's `WeierstrassCurve.LFunction`, as in
`S56/EulerCoeffCurve.lean`. -/
noncomputable local instance (priority := 2000) algebraRatAdicCompletion'
    (v : HeightOneSpectrum (𝓞 ℚ)) : Algebra ℚ (v.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

variable (E : WeierstrassCurve ℤ) (v : HeightOneSpectrum (𝓞 ℚ))

theorem algebraMap_integers_ne_zero {k : ℤ} (hk : k ≠ 0) :
    algebraMap ℤ (v.adicCompletionIntegers ℚ) k ≠ 0 := by
  intro h
  have h' := congrArg (integersEquivPadicInt v) h
  rw [integersEquivPadicInt_intCast, map_zero] at h'
  exact hk (by exact_mod_cast h')

/-- **The local polynomial at a prime where the equation is minimal with additive reduction**
(`p ∣ Δ`, `p ∣ c₄`) is `1`. -/
theorem localPolynomial_rat_of_isMinimal (hΔ0 : E.Δ ≠ 0)
    (hmin : IsMinimal (v.adicCompletionIntegers ℚ)
      ((E.map (algebraMap ℤ (v.adicCompletionIntegers ℚ))).baseChange (v.adicCompletion ℚ)))
    (hΔ : ((primesEquiv v : ℕ) : ℤ) ∣ E.Δ) (hc₄ : ((primesEquiv v : ℕ) : ℤ) ∣ E.c₄) :
    ((E.baseChange ℚ).baseChange (v.adicCompletion ℚ)).localPolynomial
        (v.adicCompletionIntegers ℚ) = 1 := by
  rw [baseChange_baseChange_adicCompletion]
  refine localPolynomial_baseChange_eq_one_of_isMinimal (v.adicCompletionIntegers ℚ) _
    (irreducible_algebraMap_integers v) ?_ hmin ?_ ?_
  · rw [map_Δ]
    exact algebraMap_integers_ne_zero v hΔ0
  · rw [map_Δ]
    simpa using (pow_dvd_algebraMap_integers_iff v 1 E.Δ).2 (by simpa using hΔ)
  · rw [map_c₄]
    simpa using (pow_dvd_algebraMap_integers_iff v 1 E.c₄).2 (by simpa using hc₄)

/-- At a prime where the equation is minimal with additive reduction, the coefficients of the
`L`-function at the powers of the prime vanish. -/
theorem LFunction_rat_of_isMinimal (hΔ0 : E.Δ ≠ 0)
    (hmin : IsMinimal (v.adicCompletionIntegers ℚ)
      ((E.map (algebraMap ℤ (v.adicCompletionIntegers ℚ))).baseChange (v.adicCompletion ℚ)))
    (hΔ : ((primesEquiv v : ℕ) : ℤ) ∣ E.Δ) (hc₄ : ((primesEquiv v : ℕ) : ℤ) ∣ E.c₄) (e : ℕ) :
    (E.baseChange ℚ).LFunction ((primesEquiv v : ℕ) ^ (e + 1)) = 0 := by
  rw [LFunction_apply_prime_pow, localPowerSeries, localPolynomial_rat_of_isMinimal E v hΔ0 hmin hΔ hc₄,
    Polynomial.coe_one]
  have h1 : PowerSeries.invOfUnit (1 : PowerSeries ℤ) 1 = 1 := by
    simpa using PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp)
  rw [h1, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero e)]

end Rat

end WeierstrassCurve

namespace TauTrack.CentralValue32

open WeierstrassCurve TauTrack.GrossZagier.TunnellCongruentNumber

/-- **Step 11 of Tate's algorithm fails for `y² = x³ − 4m²x`, `m` odd, read modulo `8`**: no
`r, s, t` give `4 ∣ 3r − s²`, `8 ∣ 2t` and `16 ∣ −4m² + 3r² − 2st` (here `4m² ≡ 4`). -/
theorem not_tate_step_eleven_mod_eight :
    ∀ r s t : ZMod 8, 2 * t = 0 → -4 + 3 * r ^ 2 - 2 * s * t = 0 → 2 * (3 * r - s ^ 2) ≠ 0 := by
  decide

theorem four_mul_sq_odd_zmod_eight {m : ℕ} (hm : Odd m) : (4 : ZMod 8) * (m : ZMod 8) ^ 2 = 4 := by
  obtain ⟨k, rfl⟩ := hm
  push_cast
  have h16 : (16 : ZMod 8) = 0 := by decide
  linear_combination (k ^ 2 + k : ZMod 8) * h16

/-- **`y² = x³ − 4m²x` is minimal at `2`** for odd `m`. -/
theorem isMinimal_congruentCurveInt_two_mul {m : ℕ} (hm : Odd m) (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : ((primesEquiv v : Nat.Primes) : ℕ) = 2) :
    IsMinimal (v.adicCompletionIntegers ℚ)
      (((congruentCurveInt (2 * m)).map (algebraMap ℤ (v.adicCompletionIntegers ℚ))).baseChange
        (v.adicCompletion ℚ)) := by
  set R := v.adicCompletionIntegers ℚ
  by_contra hmin
  obtain ⟨r, s, t, -, h₂, h₃, h₄, -⟩ :=
    exists_variableChange_pow_dvd_a₁_a₂_a₃_a₄_a₆_of_not_isMinimal
      (irreducible_algebraMap_integers v) _ hmin
  have hdvd : 8 ∣ ((primesEquiv v : Nat.Primes) : ℕ) ^ 3 := by rw [hv]; norm_num
  let ρ : R →+* ZMod 8 := ((ZMod.castHom hdvd (ZMod 8)).comp (PadicInt.toZModPow 3)).comp
    (integersEquivPadicInt v).toRingHom
  have hρint (k : ℤ) : ρ (algebraMap ℤ R k) = (k : ZMod 8) := by
    rw [algebraMap_int_eq, eq_intCast, map_intCast]
  have hρϖ : ρ (algebraMap ℤ R (((primesEquiv v : Nat.Primes) : ℕ) : ℤ)) = 2 := by
    rw [hρint, hv]
    rfl
  have key (k : ℕ) (x : R)
      (h : algebraMap ℤ R (((primesEquiv v : Nat.Primes) : ℕ) : ℤ) ^ k ∣ x) : (2 : ZMod 8) ^ k ∣ ρ x := by
    obtain ⟨c, hc⟩ := h
    exact ⟨ρ c, by rw [hc, map_mul, map_pow, hρϖ]⟩
  have e₂ := key 2 _ h₂
  have e₃ := key 3 _ h₃
  have e₄ := key 4 _ h₄
  simp only [variableChange_a₂, variableChange_a₃, variableChange_a₄, map_a₁, map_a₂, map_a₃,
    map_a₄, congruentCurveInt, map_zero, inv_one, one_pow, one_mul, mul_zero, sub_zero, add_zero,
    zero_add, Units.val_one, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat] at e₂ e₃ e₄
  rw [hρint] at e₄
  push_cast at e₄
  obtain ⟨c₂, hc₂⟩ := e₂
  obtain ⟨c₃, hc₃⟩ := e₃
  obtain ⟨c₄, hc₄⟩ := e₄
  have h8 : (2 : ZMod 8) ^ 3 = 0 := by decide
  have h16 : (2 : ZMod 8) ^ 4 = 0 := by decide
  have h4m := four_mul_sq_odd_zmod_eight hm
  refine not_tate_step_eleven_mod_eight (ρ r) (ρ s) (ρ t) ?_ ?_ ?_
  · rw [hc₃, h8, zero_mul]
  · rw [← h4m]
    linear_combination hc₄ + (c₄ : ZMod 8) * h16
  · rw [hc₂]
    linear_combination (c₂ : ZMod 8) * h8

theorem odd_of_squarefree_two_mul {m : ℕ} (hsq : Squarefree (2 * m)) : Odd m := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | h
  · exfalso
    have h22 : 2 * 2 ∣ 2 * (k + k) := ⟨k, by ring⟩
    exact Nat.prime_two.ne_one (Nat.isUnit_iff.mp (hsq 2 h22))
  · exact h

/-- **The coefficients of `L(E_n, s)` at the powers of `2` vanish**, for every squarefree `n ≥ 1`:
`E_n` has additive reduction at `2`. -/
theorem LFunction_congruentCurve_two_pow_succ {n : ℕ} (hn : 0 < n) (hsq : Squarefree n) (e : ℕ) :
    (congruentCurve n).LFunction (2 ^ (e + 1)) = 0 := by
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by rcases hev with ⟨k, hk⟩; omega⟩
    have hm : Odd m := odd_of_squarefree_two_mul hsq
    obtain ⟨v, hv⟩ := exists_place_of_prime 2 Nat.prime_two
    have hΔ0 : (congruentCurveInt (2 * m)).Δ ≠ 0 := by
      rw [Δ_congruentCurveInt]
      have : ((2 * m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
      positivity
    have h := WeierstrassCurve.LFunction_rat_of_isMinimal (congruentCurveInt (2 * m)) v hΔ0
      (isMinimal_congruentCurveInt_two_mul hm v hv)
      (by rw [hv, Δ_congruentCurveInt]; exact ⟨32 * ((2 * m : ℕ) : ℤ) ^ 6, by ring⟩)
      (by rw [hv, c₄_congruentCurveInt]; exact ⟨24 * ((2 * m : ℕ) : ℤ) ^ 2, by ring⟩) e
    rwa [hv] at h
  · have hΔ2 : (2 : ℤ) ∣ (congruentCurveInt n).Δ := by
      rw [Δ_congruentCurveInt]
      exact ⟨32 * (n : ℤ) ^ 6, by ring⟩
    have hc₄2 : (2 : ℤ) ∣ (congruentCurveInt n).c₄ := by
      rw [c₄_congruentCurveInt]
      exact ⟨24 * (n : ℤ) ^ 2, by ring⟩
    have h12_2 : ¬ (2 : ℤ) ^ 12 ∣ (congruentCurveInt n).Δ := by
      rw [Δ_congruentCurveInt]
      rintro ⟨k, hk⟩
      have hn6_even : (2 : ℤ) ∣ (n : ℤ) ^ 6 := ⟨32 * k, by linarith⟩
      have h2n6 : 2 ∣ n ^ 6 := by exact_mod_cast hn6_even
      have h2n : 2 ∣ n := Nat.prime_two.dvd_of_dvd_pow h2n6
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2n)
    exact LFunction_baseChange_prime_pow_succ_of_additive (congruentCurveInt n) 2 Nat.prime_two
      hΔ2 hc₄2 h12_2 e

end TauTrack.CentralValue32
