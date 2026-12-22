
import TauTrack.CentralValue32.CongruentCurveTwo

set_option maxHeartbeats 1600000


/-!
`TunnellCongruentNumber.congruentCurve_LFunction_eq` matches the `L`-series of `E_n` with that of
`f₃₂ ⊗ χ_{−n}` for squarefree `n ≡ 3 (mod 8)`. Since `a_p(f₃₂) = 0` for `p ≡ 3 (mod 4)` (the form
has complex multiplication by `ℚ(i)`), the twist does not see the difference between characters
that agree at the primes `p ≡ 1 (mod 4)`. This file proves the match for every squarefree `n` and
every completely multiplicative `c` with

* `c(p) = 0` at the odd primes `p ∣ n`,
* `c(p)² = 1` at the odd primes `p ∤ n`,
* `c(p) = (−n/p)` at the primes `p ≡ 1 (mod 4)`, `p ∤ n`

(`congruentCurve_LFunction_eq_of_twist`), and deduces it for the Kronecker characters of the
fundamental discriminants `D = −n`, `n`, `−4n` (`congruentCurve_LFunction_eq_chiD`). With
`D = −4n` this covers Tunnell's classes `n ≡ 1 (mod 8)` (`D = −4n`) and `n = 2m`, `m ≡ 1 (mod 4)`
(`D = −8m`), and with `D = n`, `−n` every odd `n`.

The coefficients at `2^{e+1}` vanish on both sides (`CongruentCurveTwo.lean` for `E_n`); at the odd
primes dividing `n` the reduction is additive; at the good primes the trace of Frobenius of `E_n`
is `(−n/p)·a_p(E₁)` (the quadratic twist), and the recurrence `a(p^{e+2}) = a_p a(p^{e+1}) −
p a(p^e)` is twisted by `c(p)` because `c(p)² = 1`.

* `TauTrack.CentralValue32.LFunction_E32Q_eq_zero_of_mod_four`: `a_k(f₃₂) = 0` unless
  `k ≡ 1 (mod 4)`.
* `TauTrack.CentralValue32.congruentCurve_LFunction_eq_of_twist`,
  `TauTrack.CentralValue32.congruentCurve_LFunction_eq_chiD`: the matches.
* `TauTrack.CentralValue32.qExpansion_twistChiD_eta32_eq_congruentCurve`,
  `exists_isContinuationOn_univ_congruentCurve_of_chiD`, `eqOn_L_twistChiD_congruentCurve`: the
  `q`-expansion of `f₃₂ ⊗ χ_D` is the `L`-series of `E_n`, which therefore continues to an entire
  function, and every continuation agrees with `L(f₃₂ ⊗ χ_D, s)`.
* `exists_isContinuationOn_univ_of_qExpansion`, `eqOn_L_of_qExpansion`: the same for any cusp form
  of level `Γ₁(N)` whose `q`-expansion is a given integer sequence.
-/

open Complex ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
  WeierstrassCurve TauCeti PowerSeries
open scoped MatrixGroups

namespace TauTrack.CentralValue32

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellCongruentNumber
open TauTrack.GrossZagier.RankinSelbergOne (twistChiD)
open TauTrack.GrossZagier.TunnellWaldspurger (qExpansion_twistChiD_eta32_eq_E32Q_LFunction)
open TauTrack.GrossZagier.TunnellQuaternions (eta32FormGamma0)
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.S54 (curve32 eta32Series coeff_eta32Series_of_mod_four)
open TauTrack.S56 (E32Q modularity_32a LFunction_E32Q_prime LFunction_E32Q_prime_pow_add_two
  LFunction_E32Q_two_pow)
open TauCeti.Multiquadratic

/-! ### The support of `f₃₂` -/

/-- **`a_k(f₃₂) = 0` unless `k ≡ 1 (mod 4)`**: `f₃₂ = q ∏(1 − q^{4n})²(1 − q^{8n})²`. -/
theorem LFunction_E32Q_eq_zero_of_mod_four {k : ℕ} (hk : k % 4 ≠ 1) : E32Q.LFunction k = 0 := by
  rw [modularity_32a, coeff_eta32Series_of_mod_four hk]

/-- `a_p(E₁) = 0` at the primes `p ≢ 1 (mod 4)`. -/
theorem frobeniusTrace_curve32_eq_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (h4 : p % 4 ≠ 1) :
    (curve32 (ZMod p)).frobeniusTrace = 0 := by
  rw [← LFunction_E32Q_prime p hp2, LFunction_E32Q_eq_zero_of_mod_four h4]

/-! ### The trace of Frobenius of `E_n` -/

/-- **The quadratic twist at a good prime**: `a_p(E_n) = (−n/p)·a_p(E₁)` for `p ≠ 2`, `p ∤ n`. -/
theorem frobeniusTrace_congruentCurveInt_legendre {n p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hpn : ¬ p ∣ n) :
    ((congruentCurveInt n).map (Int.castRingHom (ZMod p))).frobeniusTrace =
      legendreSym p (-(n : ℤ)) * (curve32 (ZMod p)).frobeniusTrace := by
  have hn_zmod : (n : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hmap : (congruentCurveInt n).map (Int.castRingHom (ZMod p)) =
      TauTrack.Zeta12.shortW (-1 * (n : ZMod p) ^ 2) (0 * (n : ZMod p) ^ 3) := by
    ext <;> simp [congruentCurveInt, TauTrack.Zeta12.shortW]
  calc ((congruentCurveInt n).map (Int.castRingHom (ZMod p))).frobeniusTrace
      = quadraticChar (ZMod p) (n : ZMod p) * (curve32 (ZMod p)).frobeniusTrace := by
          rw [hmap, TauTrack.Zeta12.frobeniusTrace_shortW_twist
            (TauTrack.Zeta12.ringChar_zmod_ne_two p hp2) (-1) 0 (n : ZMod p) hn_zmod,
            ← TauTrack.Zeta12.curve32_eq_shortW p]
    _ = quadraticChar (ZMod p) (n : ZMod p) *
          (quadraticChar (ZMod p) (-1) * (curve32 (ZMod p)).frobeniusTrace) := by
          rw [TauTrack.Zeta12.quadraticChar_neg_one_mul_frobeniusTrace_curve32 p]
    _ = legendreSym p (-(n : ℤ)) * (curve32 (ZMod p)).frobeniusTrace := by
          rw [← mul_assoc, ← map_mul, legendreSym]
          congr 2
          push_cast
          ring

/-! ### The twisting lemma -/

/-- **`L(E_n, s)` is the twist of `L(f₃₂, s)` by any completely multiplicative `c` that vanishes
at the odd primes of `n`, squares to `1` at the other odd primes, and is `(−n/p)` at the primes
`p ≡ 1 (mod 4)`**: `a_k(E_n) = c(k)·a_k(E₁)` for every `k`. -/
theorem congruentCurve_LFunction_eq_of_twist {n : ℕ} (hn : 0 < n) (hsq : Squarefree n)
    (c : ℕ → ℤ) (hc1 : c 1 = 1) (hcmul : ∀ a b, c (a * b) = c a * c b)
    (hbad : ∀ p, p.Prime → p ≠ 2 → p ∣ n → c p = 0)
    (hgood : ∀ p, p.Prime → p ≠ 2 → ¬ p ∣ n → c p ^ 2 = 1)
    (hsplit : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → ¬ p ∣ n → c p = legendreSym p (-(n : ℤ)))
    (k : ℕ) :
    (congruentCurve n).LFunction k = c k * E32Q.LFunction k := by
  have hpow : ∀ p i, c (p ^ i) = c p ^ i := by
    intro p i
    induction i with
    | zero => simp [hc1]
    | succ i ih => rw [pow_succ, hcmul, ih, pow_succ]
  let T : ArithmeticFunction ℤ := ⟨fun k ↦ c k * E32Q.LFunction k, by simp⟩
  have hT : ∀ k, T k = c k * E32Q.LFunction k := fun _ ↦ rfl
  have hTmul : T.IsMultiplicative := by
    refine ⟨by simp [hT, hc1], fun {a b} hab ↦ ?_⟩
    simp only [hT, hcmul, E32Q.isMultiplicative_LFunction.map_mul_of_coprime hab]
    ring
  have key : (congruentCurve n).LFunction = T := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
      _ (congruentCurve n).isMultiplicative_LFunction _ hTmul]
    intro p i hp
    have : Fact p.Prime := ⟨hp⟩
    by_cases hp2 : p = 2
    · subst hp2
      cases i with
      | zero =>
        rw [pow_zero, (congruentCurve n).isMultiplicative_LFunction.map_one, hTmul.map_one]
      | succ e =>
        rw [LFunction_congruentCurve_two_pow_succ hn hsq e, hT, LFunction_E32Q_two_pow e,
          mul_zero]
    · by_cases hpn : p ∣ n
      · cases i with
        | zero =>
          rw [pow_zero, (congruentCurve n).isMultiplicative_LFunction.map_one, hTmul.map_one]
        | succ e =>
          have hpnZ : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hpn
          have hΔp : (p : ℤ) ∣ (congruentCurveInt n).Δ := by
            rw [Δ_congruentCurveInt]
            exact dvd_mul_of_dvd_right (dvd_pow hpnZ (by norm_num)) 64
          have hc₄p : (p : ℤ) ∣ (congruentCurveInt n).c₄ := by
            rw [c₄_congruentCurveInt]
            exact dvd_mul_of_dvd_right (dvd_pow hpnZ (by norm_num)) 48
          have h12_p : ¬ (p : ℤ) ^ 12 ∣ (congruentCurveInt n).Δ := by
            rw [Δ_congruentCurveInt]
            intro hdvd
            have hdvd_nat : p ^ 12 ∣ 64 * n ^ 6 := by exact_mod_cast hdvd
            have hcop64 : Nat.Coprime (p ^ 12) 64 := by
              rw [show (64 : ℕ) = 2 ^ 6 by norm_num]
              exact ((hp.coprime_iff_not_dvd.mpr fun h ↦
                hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).pow_left 12).pow_right 6
            have hp12_n6 : (p ^ 2) ^ 6 ∣ n ^ 6 := by
              rw [show (p ^ 2) ^ 6 = p ^ 12 by ring]
              exact hcop64.dvd_of_dvd_mul_left hdvd_nat
            have hp2_n : p * p ∣ n := by
              rw [← sq]
              exact (Nat.pow_dvd_pow_iff (by norm_num : 6 ≠ 0)).mp hp12_n6
            exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hp2_n))
          rw [congruentCurve,
            LFunction_baseChange_prime_pow_succ_of_additive (congruentCurveInt n) p hp
              hΔp hc₄p h12_p e,
            hT, hpow, hbad p hp hp2 hpn, zero_pow (Nat.succ_ne_zero e), zero_mul]
      · -- Good reduction: `p ≠ 2` and `p ∤ n`.
        have hnot_dvd_Δ : ¬ (p : ℤ) ∣ (congruentCurveInt n).Δ := by
          rw [Δ_congruentCurveInt]
          intro hdvd
          have hdvd_nat : p ∣ 64 * n ^ 6 := by exact_mod_cast hdvd
          rcases hp.dvd_mul.mp hdvd_nat with hp64 | hpn6
          · rw [show (64 : ℕ) = 2 ^ 6 by norm_num] at hp64
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp64))
          · exact hpn (hp.dvd_of_dvd_pow hpn6)
        have htr : ((congruentCurveInt n).map (Int.castRingHom (ZMod p))).frobeniusTrace =
            c p * (curve32 (ZMod p)).frobeniusTrace := by
          rw [frobeniusTrace_congruentCurveInt_legendre hp2 hpn]
          by_cases h4 : p % 4 = 1
          · rw [hsplit p h4 hpn]
          · rw [frobeniusTrace_curve32_eq_zero p hp2 h4, mul_zero, mul_zero]
        have hc2 : c p ^ 2 = 1 := hgood p hp hp2 hpn
        induction i using Nat.twoStepInduction with
        | zero =>
          rw [pow_zero, (congruentCurve n).isMultiplicative_LFunction.map_one, hTmul.map_one]
        | one =>
          rw [pow_one, congruentCurve, LFunction_baseChange_prime (congruentCurveInt n) p
            hnot_dvd_Δ, htr, hT, LFunction_E32Q_prime p hp2]
        | more e ih0 ih1 =>
          rw [congruentCurve,
            LFunction_baseChange_prime_pow_add_two (congruentCurveInt n) p hnot_dvd_Δ e]
          change _ * (congruentCurve n).LFunction (p ^ (e + 1)) -
            (p : ℤ) * (congruentCurve n).LFunction (p ^ e) = _
          rw [ih0, ih1, htr, hT, hT, hT, hpow, hpow, hpow,
            LFunction_E32Q_prime_pow_add_two p hp2 e]
          set a : ℤ := c p
          set ap : ℤ := (curve32 (ZMod p)).frobeniusTrace
          calc (a * ap) * (a ^ (e + 1) * E32Q.LFunction (p ^ (e + 1))) -
                (p : ℤ) * (a ^ e * E32Q.LFunction (p ^ e))
              = a ^ (e + 2) * (ap * E32Q.LFunction (p ^ (e + 1))) -
                1 * (a ^ e * ((p : ℤ) * E32Q.LFunction (p ^ e))) := by ring
            _ = a ^ (e + 2) * (ap * E32Q.LFunction (p ^ (e + 1))) -
                a ^ 2 * (a ^ e * ((p : ℤ) * E32Q.LFunction (p ^ e))) := by rw [hc2]
            _ = a ^ (e + 2) *
                (ap * E32Q.LFunction (p ^ (e + 1)) - (p : ℤ) * E32Q.LFunction (p ^ e)) := by ring
  rw [key, hT]

/-! ### The Kronecker characters `χ_{−n}`, `χ_n`, `χ_{−4n}` -/

/-- **`L(E_n, s) = L(f₃₂ ⊗ χ_D, s)` coefficientwise** for every squarefree `n ≥ 1` and every
fundamental discriminant `D ∈ {−n, n, −4n}`: `a_k(E_n) = χ_D(k)·a_k(E₁)` for every `k`. -/
theorem congruentCurve_LFunction_eq_chiD {n : ℕ} (hn : 0 < n) (hsq : Squarefree n) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hDn : D = -n ∨ D = n ∨ D = -4 * n) (k : ℕ) :
    (congruentCurve n).LFunction k =
      fundamentalDiscriminantChar D hD (k : ZMod D.natAbs) * E32Q.LFunction k := by
  refine congruentCurve_LFunction_eq_of_twist hn hsq
    (fun k ↦ fundamentalDiscriminantChar D hD (k : ZMod D.natAbs)) (by simp)
    (fun a b ↦ by simp only [Nat.cast_mul, map_mul]) ?_ ?_ ?_ k
  · intro p hp hp2 hpn
    apply MulChar.map_nonunit
    rw [ZMod.isUnit_iff_coprime]
    intro hcop
    have hpD : p ∣ D.natAbs := by
      rcases hDn with rfl | rfl | rfl
      · simpa using hpn
      · simpa using hpn
      · rw [Int.natAbs_mul]
        exact Dvd.dvd.mul_left (by simpa using hpn) _
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl hpD)
  · intro p hp hp2 hpn
    have : Fact p.Prime := ⟨hp⟩
    have hleg : fundamentalDiscriminantChar D hD (p : ZMod D.natAbs) = legendreSym p D := by
      simpa using fundamentalDiscriminantChar_natCast_eq_legendreSym hD hp2
    rw [hleg]
    refine legendreSym.sq_one p ?_
    have hn0 : (n : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    rcases hDn with rfl | rfl | rfl
    · push_cast; exact neg_ne_zero.mpr hn0
    · push_cast; exact hn0
    · push_cast
      have h4 : (4 : ZMod p) ≠ 0 := by
        rw [show (4 : ZMod p) = 2 * 2 by norm_num]
        exact mul_ne_zero h2 h2
      exact mul_ne_zero (neg_ne_zero.mpr h4) hn0
  · intro p hpF hp4 hpn
    have hp : p.Prime := hpF.out
    have hp2 : p ≠ 2 := by omega
    have hleg : fundamentalDiscriminantChar D hD (p : ZMod D.natAbs) = legendreSym p D := by
      simpa using fundamentalDiscriminantChar_natCast_eq_legendreSym hD hp2
    rw [hleg]
    rcases hDn with rfl | rfl | rfl
    · rfl
    · have hmul := legendreSym.mul p (-1) (-(n : ℤ))
      rw [neg_one_mul, neg_neg] at hmul
      rw [hmul, legendreSym.at_neg_one hp2, ZMod.χ₄_nat_one_mod_four hp4, one_mul]
    · rw [show (-4 * (n : ℤ)) = 2 ^ 2 * (-(n : ℤ)) by ring, legendreSym.mul,
        legendreSym.sq_one' p, one_mul]
      intro h
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)

/-! ### Continuations from a `q`-expansion -/

/-- A cusp form of weight `2` on `Γ₁(N)` whose `q`-expansion is the integer sequence `a`: the
`L`-series of `a` continues to an entire function. -/
theorem exists_isContinuationOn_univ_of_qExpansion {N : ℕ} [NeZero N]
    (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) (a : ArithmeticFunction ℤ)
    (h : ∀ k : ℕ, (qExpansion 1 F).coeff k = (a k : ℂ)) :
    ∃ G, LSeries.IsContinuationOn ((↑) ∘ a) G Set.univ := by
  have hE := CuspForm.hasEntireExtension_qExpansion_coeff F
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at hE
  have ha : (fun m ↦ (qExpansion 1 F).coeff m) = ((↑) ∘ a : ℕ → ℂ) := by
    funext m
    exact h m
  rw [ha] at hE
  exact hE.exists_isContinuationOn_univ

/-- Every continuation of the `L`-series of `a` agrees with `L(F, s)` on its domain, for a cusp
form `F` of weight `2` on `Γ₁(N)` with `q`-expansion `a`. -/
theorem eqOn_L_of_qExpansion {N : ℕ} [NeZero N]
    (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) (a : ArithmeticFunction ℤ)
    (h : ∀ k : ℕ, (qExpansion 1 F).coeff k = (a k : ℂ)) {G : ℂ → ℂ} {U : Set ℂ}
    (hG : LSeries.IsContinuationOn ((↑) ∘ a) G U) :
    Set.EqOn G (ModularForm.L two_pos F) U := by
  refine TauTrack.S48.eqOn_of_differentiable_of_eq_on_lt_re hG
    (CuspForm.differentiable_L two_pos F) (c := 2) fun {s} hs ↦ ?_
  have hL := CuspForm.LSeries_qExpansion_coeff_eq two_pos F (s := s) (by norm_num; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at hL
  have hL' : ModularForm.L two_pos F s =
      LSeries (fun m ↦ (qExpansion 1 F).coeff m) s := by
    simpa using hL.symm
  rw [hL']
  congr 1
  funext m
  exact h m

/-! ### The twist `f₃₂ ⊗ χ_D` and the curve -/

/-- **The `q`-expansion of `f₃₂ ⊗ χ_D` is the `L`-series of `E_n`**, for squarefree `n ≥ 1` and
`D ∈ {−n, n, −4n}` fundamental. -/
theorem qExpansion_twistChiD_eta32_eq_congruentCurve {n : ℕ} (hn : 0 < n) (hsq : Squarefree n)
    {D : ℤ} (hD : Int.IsFundamentalDiscr D) (hDn : D = -n ∨ D = n ∨ D = -4 * n)
    [NeZero D.natAbs] (k : ℕ) :
    (qExpansion 1 (twistChiD 32 hD eta32FormGamma0)).coeff k =
      ((congruentCurve n).LFunction k : ℂ) := by
  rw [qExpansion_twistChiD_eta32_eq_E32Q_LFunction hD k,
    congruentCurve_LFunction_eq_chiD hn hsq hD hDn k, Int.cast_mul, chiD,
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]

/-- **`L(E_n, s)` continues to an entire function**, for every squarefree `n ≥ 1` admitting a
fundamental discriminant `D ∈ {−n, n, −4n}` (that is, every squarefree `n`). -/
theorem exists_isContinuationOn_univ_congruentCurve_of_chiD {n : ℕ} (hn : 0 < n)
    (hsq : Squarefree n) {D : ℤ} (hD : Int.IsFundamentalDiscr D)
    (hDn : D = -n ∨ D = n ∨ D = -4 * n) :
    ∃ F, LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F Set.univ := by
  have : NeZero D.natAbs := hD.neZero_natAbs
  exact exists_isContinuationOn_univ_of_qExpansion (twistChiD 32 hD eta32FormGamma0) _
    (qExpansion_twistChiD_eta32_eq_congruentCurve hn hsq hD hDn)

/-- **Every continuation of `L(E_n, s)` is `L(f₃₂ ⊗ χ_D, s)`** on its domain. -/
theorem eqOn_L_twistChiD_congruentCurve {n : ℕ} (hn : 0 < n) (hsq : Squarefree n) {D : ℤ}
    (hD : Int.IsFundamentalDiscr D) (hDn : D = -n ∨ D = n ∨ D = -4 * n) [NeZero D.natAbs]
    {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U) :
    Set.EqOn F (ModularForm.L two_pos (twistChiD 32 hD eta32FormGamma0)) U :=
  eqOn_L_of_qExpansion _ _ (qExpansion_twistChiD_eta32_eq_congruentCurve hn hsq hD hDn) hF

end TauTrack.CentralValue32
