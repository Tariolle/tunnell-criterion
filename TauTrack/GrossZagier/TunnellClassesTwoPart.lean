
import TauTrack.GrossZagier.TunnellClassesWitness

set_option maxHeartbeats 1600000


/-!
`CentralValue32.ThetaTrace` evaluates `tr_{N|D| → N}(Θ_K · E₁^{(N, D)})` when `|D| ∣ N` and every
prime of `N` divides `D`. Here `|D| = q₁ q₂` with `q₂ ∣ N` (and every prime of `N` dividing `D`),
and the trace is taken over the `q₂` cosets `[1, 0; N q₁ c, 1]`, `c mod q₂`, of `Γ₀(N|D|)` in
`Γ₀(N q₁)`:

* `sum_localF_lowerUnip_neg_mul`, `sum_thetaKCoeff_lowerUnip_neg_mul`: the coefficients of
  `Θ_K ∣ [1, 0; q₁c, 1]`, summed over `c mod q₂`, are `a(n/q₁)` for `q₁ ∣ n` and `0` otherwise,
  `a` the coefficients of `Θ_K`;
* `hasSum_sum_thetaK_slash_lowerUnip_mul`: `Σ_{c mod q₂} (Θ_K ∣ [1, 0; q₁c, 1])(w) = Θ_K(w/q₂)`;
* **`qExpansion_traceMF_thetaKE1Prod_coeff_mul`**: for `N = e·q₂`, the trace
  `Γ₀(N|D|) → Γ₀(N q₁)` of `Θ_K · E₁^{(N, D)}` is `N·Θ_K(z)·Θ_K(e z)`: its `k`-th coefficient is
  `N·Σ_j a(k − e j)·a(j)`.

The case `q₁ = 1` is `CentralValue32.qExpansion_traceMF_thetaKE1Prod_coeff`; here `1 < q₁`.

For Tunnell's classes at level `32`:

* `qExpansion_traceTwo_S_coeff`: `D = −4n`, `n` odd: the trace `Γ₀(128n) → Γ₀(32n)` is
  `32·Θ_K(z)·Θ_K(8z)`;
* `qExpansion_traceTwo_U_coeff`: `D = −8m`, `m` odd: the trace `Γ₀(256m) → Γ₀(32m)` is
  `32·Θ_K(z)·Θ_K(4z)`;
* `peterssonInnerCosetsMF_traceMF_traceMF`: the Petersson product of a cusp form of level `N₁`
  with a trace does not change when the trace is taken in two steps, so the hypotheses
  `TraceHeightS`, `TraceHeightU` may be replaced by the corresponding identities for the traces
  `Γ₀(32n) → Γ₀(32)`, `Γ₀(32m) → Γ₀(32)` of these two explicit forms.
-/

open Complex ModularForm UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossTraceAllD
open TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.CentralValue32
open scoped MatrixGroups

namespace TauTrack.GrossZagier.TunnellClasses

/-! ### The coset decomposition -/

/-- `traceMF_apply_of_relIndex` for a level written as `M = N·q`. -/
theorem traceMF_apply_of_relIndex_eq {N q M : ℕ} [NeZero N] [NeZero q] [NeZero M] {k : ℤ}
    (hM : M = N * q) (hNM : N ∣ M) (hrel : (Gamma0 M).relIndex (Gamma0 N) = q)
    (h : ModularForm ((Gamma0 M).map (mapGL ℝ)) k) (z : ℍ) :
    (traceMF N M hNM h) z =
      ∑ c : ZMod q, ((⇑h : ℍ → ℂ) ∣[k] lowerUnip ((N : ℤ) * (c.val : ℤ))) z := by
  subst hM
  exact traceMF_apply_of_relIndex hrel h z

/-! ### The local sums -/

/-- The local factors `localF` at `[1, 0; −q₁c, 1]`, summed over `c mod q₂` (`q = q₁q₂`): the
Gauss sum `Σ_l χ(l)·e(k l / q)` if `q₁ ∣ r`, and `0` otherwise. -/
theorem sum_localF_lowerUnip_neg_mul {q q₁ q₂ : ℕ} [NeZero q] [NeZero q₂] (hq : q = q₁ * q₂)
    (χ : DirichletCharacter ℂ q) (r k : ℕ) :
    ∑ c : ZMod q₂, localF q χ (lowerUnip (-((q₁ * c.val : ℕ) : ZMod q))) r k =
      if q₁ ∣ r then ∑ l : ZMod q, χ l * ZMod.stdAddChar ((k : ZMod q) * l) else 0 := by
  have hq₁ : q₁ ≠ 0 := by
    rintro rfl
    exact NeZero.ne q (by simpa using hq)
  have hqz : (q : ℤ) = (q₁ : ℤ) * (q₂ : ℤ) := by exact_mod_cast hq
  simp only [localF]
  rw [Finset.sum_comm]
  have hv : ∀ l c : ZMod q,
      charWeightOne q χ (![(r : ZMod q), l] ᵥ* (lowerUnip c : Matrix (Fin 2) (Fin 2) (ZMod q))) =
        if (r : ZMod q) + l * c = 0 then χ l else 0 := by
    intro l c
    simp [charWeightOne, lowerUnip, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  simp only [hv]
  split_ifs with hr
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    by_cases hl : IsUnit l
    · obtain ⟨r', rfl⟩ := hr
      have hcop : Nat.Coprime l.val q₂ := by
        have h := (ZMod.isUnit_iff_coprime l.val q).mp (by rwa [ZMod.natCast_zmod_val])
        exact Nat.Coprime.coprime_dvd_right ⟨q₁, by rw [hq, mul_comm]⟩ h
      have hinv : ((l.val : ℕ) : ZMod q₂) * ((l.val : ℕ) : ZMod q₂)⁻¹ = 1 :=
        ZMod.coe_mul_inv_eq_one _ hcop
      have hiff : ∀ c : ZMod q₂,
          (((q₁ * r' : ℕ) : ZMod q) + l * -((q₁ * c.val : ℕ) : ZMod q) = 0) ↔
            c = (r' : ZMod q₂) * ((l.val : ℕ) : ZMod q₂)⁻¹ := by
        intro c
        have h1 : ((q₁ * r' : ℕ) : ZMod q) + l * -((q₁ * c.val : ℕ) : ZMod q) =
            (((q₁ : ℤ) * ((r' : ℤ) - (l.val : ℤ) * (c.val : ℤ)) : ℤ) : ZMod q) := by
          have hl' := ZMod.natCast_zmod_val l
          push_cast
          rw [hl']
          ring
        rw [h1, ZMod.intCast_zmod_eq_zero_iff_dvd, hqz,
          mul_dvd_mul_iff_left (by exact_mod_cast hq₁),
          ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val c]
        constructor
        · intro h
          have hr' : (r' : ZMod q₂) = ((l.val : ℕ) : ZMod q₂) * c := by linear_combination h
          rw [hr']
          linear_combination (-c) * hinv
        · intro h
          rw [h]
          linear_combination (-(r' : ZMod q₂)) * hinv
      simp only [hiff]
      rw [Finset.sum_ite_eq']
      simp
    · simp [MulChar.map_nonunit χ hl]
  · have hz : ∀ (l : ZMod q) (c : ZMod q₂),
        ¬ ((r : ZMod q) + l * -((q₁ * c.val : ℕ) : ZMod q) = 0) := by
      intro l c h
      apply hr
      have hd : q₁ ∣ q := ⟨q₂, hq⟩
      have h' := congrArg (ZMod.castHom hd (ZMod q₁)) h
      simp only [map_add, map_mul, map_neg, map_natCast, Nat.cast_mul, ZMod.natCast_self,
        zero_mul, neg_zero, mul_zero, add_zero, map_zero] at h'
      exact (ZMod.natCast_eq_zero_iff r q₁).mp h'
    refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    rw [ite_eq_right (hz l c), zero_mul]

section ThetaLocal

variable {D : ℤ} [NeZero D.natAbs]

/-- The coefficients of `Θ_K ∣ [1, 0; q₁c, 1]`, summed over `c mod q₂` (`|D| = q₁q₂`, `1 < q₁`):
`a(n/q₁)` if `q₁ ∣ n`, and `0` otherwise. -/
theorem sum_thetaKCoeff_lowerUnip_neg_mul {q₁ q₂ : ℕ} [NeZero q₂] (hD_neg : D < 0)
    (hD : Int.IsFundamentalDiscr D) (hq : D.natAbs = q₁ * q₂) (hq₁ : 1 < q₁) (n : ℕ) :
    ∑ c : ZMod q₂, thetaKCoeff hD (lowerUnip (-((q₁ * c.val : ℕ) : ZMod D.natAbs))) n =
      if q₁ ∣ n then (qExpansion 1 (thetaK hD)).coeff (n / q₁) else 0 := by
  have hprim : (chiD hD).IsPrimitive :=
    TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast hD
  have hG : gaussSum (chiD hD) ZMod.stdAddChar ≠ 0 := by
    rw [TauTrack.ShimuraKohnen.gaussSum_chiD hD hD_neg]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
      (Nat.cast_pos.mpr (NeZero.pos D.natAbs)))) Complex.I_ne_zero
  rcases eq_or_ne n 0 with rfl | hn
  · have hχ0 : ∀ c : ZMod q₂, chiD hD (-((q₁ * c.val : ℕ) : ZMod D.natAbs)) = 0 := by
      intro c
      refine MulChar.map_nonunit _ fun hu ↦ ?_
      rw [IsUnit.neg_iff, ZMod.isUnit_iff_coprime] at hu
      have := Nat.eq_one_of_dvd_coprimes hu (dvd_mul_right q₁ c.val) ⟨q₂, hq⟩
      omega
    have h0 : ∀ c : ZMod q₂, (-((q₁ * c.val : ℕ) : ZMod D.natAbs) = 0) ↔ c = 0 := by
      intro c
      rw [neg_eq_zero, ZMod.natCast_eq_zero_iff, hq,
        Nat.mul_dvd_mul_iff_left (by omega), ← ZMod.natCast_eq_zero_iff,
        ZMod.natCast_zmod_val]
    rw [ite_eq_left (dvd_zero _), Nat.zero_div, qExpansion_thetaK_coeff_zero hD_neg hD]
    simp only [thetaKCoeff, ↓reduceIte, thetaKConstCoeff, lowerUnip_apply_one_zero,
      lowerUnip_apply_one_one, map_one, hχ0, h0, zero_mul, add_zero]
    rw [← Finset.sum_mul, Finset.sum_ite_eq']
    simp [thetaKConstTerm]
  · simp only [thetaKCoeff, hn, ↓reduceIte]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [sum_localF_lowerUnip_neg_mul hq]
    have hgs : ∀ k : ℕ, ∑ l : ZMod D.natAbs, chiD hD l * ZMod.stdAddChar ((k : ZMod D.natAbs) * l) =
        chiD hD (k : ZMod D.natAbs) * gaussSum (chiD hD) ZMod.stdAddChar := by
      intro k
      have h := gaussSum_mulShift_of_isPrimitive (ZMod.stdAddChar (N := D.natAbs)) hprim
        (k : ZMod D.natAbs)
      rw [chiD_inv_eq_self hD] at h
      rw [← h]
      rfl
    simp only [hgs]
    have hite : ∀ r : ℕ, (if q₁ ∣ r then chiD hD ((n / r : ℕ) : ZMod D.natAbs) *
        gaussSum (chiD hD) ZMod.stdAddChar else 0) =
        (if q₁ ∣ r then chiD hD ((n / r : ℕ) : ZMod D.natAbs) else 0) *
          gaussSum (chiD hD) ZMod.stdAddChar := by
      intro r
      split_ifs <;> simp
    simp only [hite]
    rw [← Finset.sum_mul, ← mul_assoc, mul_comm _ (∑ _ ∈ _, _), mul_assoc, inv_mul_cancel₀ hG,
      mul_one]
    split_ifs with hdvd
    · obtain ⟨m, rfl⟩ := hdvd
      have hm : m ≠ 0 := fun h ↦ hn (by rw [h, mul_zero])
      rw [Nat.mul_div_cancel_left _ (by omega), qExpansion_thetaK_coeff hD_neg hD hm, rK,
        ← Nat.sum_div_divisors m fun d ↦ chiD hD (d : ZMod D.natAbs), ← Finset.sum_filter]
      refine Finset.sum_nbij' (fun r ↦ r / q₁) (fun r' ↦ q₁ * r') ?_ ?_ ?_ ?_ ?_
      · intro r hr
        obtain ⟨hr1, ⟨r', rfl⟩⟩ := Finset.mem_filter.mp hr
        rw [Nat.mul_div_cancel_left _ (by omega), Nat.mem_divisors]
        exact ⟨(Nat.mul_dvd_mul_iff_left (by omega)).mp (Nat.dvd_of_mem_divisors hr1), hm⟩
      · intro r' hr'
        rw [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨Nat.mul_dvd_mul_left q₁ (Nat.dvd_of_mem_divisors hr'), hn⟩, dvd_mul_right _ _⟩
      · intro r hr
        exact Nat.mul_div_cancel' (Finset.mem_filter.mp hr).2
      · intro r' _
        exact Nat.mul_div_cancel_left _ (by omega)
      · intro r hr
        obtain ⟨-, ⟨r', rfl⟩⟩ := Finset.mem_filter.mp hr
        rw [Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_mul_left _ _ (by omega)]
    · refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [ite_eq_right]
      exact fun h ↦ hdvd (h.trans (Nat.dvd_of_mem_divisors hr))

/-- `Σ_{c mod q₂} Θ_K ∣ [1, 0; q₁c, 1] (w) = Θ_K(w/q₂)`, as a `q`-series in `e(w/q₂)`. -/
theorem hasSum_sum_thetaK_slash_lowerUnip_mul {q₁ q₂ : ℕ} [NeZero q₂] (hD_neg : D < 0)
    (hD : Int.IsFundamentalDiscr D) (hq : D.natAbs = q₁ * q₂) (hq₁ : 1 < q₁) (w : ℍ) :
    HasSum
      (fun m : ℕ ↦ (qExpansion 1 (thetaK hD)).coeff m *
        Function.Periodic.qParam (q₂ : ℝ) (w : ℂ) ^ m)
      (∑ c : ZMod q₂,
        ((⇑(thetaK hD) : ℍ → ℂ) ∣[(1 : ℤ)] lowerUnip ((q₁ * c.val : ℕ) : ℤ)) w) := by
  have h := hasSum_sum (s := Finset.univ) fun (c : ZMod q₂) _ ↦
    thetaK_slash_hasSum hD_neg hD (lowerUnip ((q₁ * c.val : ℕ) : ℤ)) w
  have hqpow : Function.Periodic.qParam (D.natAbs : ℝ) (w : ℂ) ^ q₁ =
      Function.Periodic.qParam (q₂ : ℝ) (w : ℂ) := by
    have h1 : (q₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (q₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q₂)
    rw [Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    rw [hq]
    push_cast
    field_simp
  have hinj : Function.Injective (fun m : ℕ ↦ q₁ * m) :=
    fun a b hab ↦ Nat.eq_of_mul_eq_mul_left (by omega) hab
  have h' : HasSum (fun n : ℕ ↦ (if q₁ ∣ n then (qExpansion 1 (thetaK hD)).coeff (n / q₁) else 0) *
      Function.Periodic.qParam (D.natAbs : ℝ) (w : ℂ) ^ n)
      (∑ c : ZMod q₂,
        ((⇑(thetaK hD) : ℍ → ℂ) ∣[(1 : ℤ)] lowerUnip ((q₁ * c.val : ℕ) : ℤ)) w) := by
    refine h.congr_fun fun n ↦ ?_
    rw [← sum_thetaKCoeff_lowerUnip_neg_mul hD_neg hD hq hq₁ n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [lowerUnip_inv, map_lowerUnip]
    simp
  rw [← hinj.hasSum_iff] at h'
  · refine h'.congr_fun fun m ↦ ?_
    simp only [Function.comp]
    rw [ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by omega), pow_mul, hqpow]
  · intro x hx
    rw [ite_eq_right, zero_mul]
    rintro ⟨m, rfl⟩
    exact hx ⟨m, rfl⟩

end ThetaLocal

/-! ### The trace over the cosets `[1, 0; N q₁ c, 1]`, `c mod q₂` -/

section Trace

variable {D : ℤ} [NeZero D.natAbs]

/-- The trace `Γ₀(N|D|) → Γ₀(N q₁)` of `Θ_K · E₁^{(N, D)}` (`|D| = q₁q₂`, `q₂ ∣ N`, every prime
of `N` dividing `D`) is `N·Θ_K(z)·Σ_{c mod q₂} (Θ_K ∣ [1, 0; q₁c, 1])(N z)`. -/
theorem traceMF_thetaKE1Prod_apply_mul {N q₁ q₂ : ℕ} [NeZero N] [NeZero q₁] [NeZero q₂]
    (hD : Int.IsFundamentalDiscr D) (hq : D.natAbs = q₁ * q₂) (hq₂N : q₂ ∣ N)
    (hrad : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ D.natAbs) (hdvd : N * q₁ ∣ N * D.natAbs)
    (hrel : (Gamma0 (N * D.natAbs)).relIndex (Gamma0 (N * q₁)) = q₂) (z : ℍ) :
    (traceMF (N * q₁) (N * D.natAbs) hdvd (thetaKE1Prod N hD)) z =
      (N : ℂ) * (thetaK hD z * ∑ c : ZMod q₂,
        ((⇑(thetaK hD) : ℍ → ℂ) ∣[(1 : ℤ)] lowerUnip ((q₁ * c.val : ℕ) : ℤ))
          (TauCeti.scaleGL N • z)) := by
  have hcoe : (⇑(thetaKE1Prod N hD) : ℍ → ℂ) = (N : ℂ) • ⇑(thetaKProd N hD) := by
    funext τ
    rw [thetaKE1Prod_apply_of_radical hD hrad, Pi.smul_apply, coe_thetaKProd, smul_eq_mul]
  rw [traceMF_apply_of_relIndex_eq (by rw [hq, mul_assoc]) hdvd hrel, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hcoe, ModularForm.SL_smul_slash, Pi.smul_apply, smul_eq_mul]
  congr 1
  set γ : SL(2, ℤ) := lowerUnip (((N * q₁ : ℕ) : ℤ) * (c.val : ℤ)) with hγdef
  have hN : (N : ℤ) ∣ γ 1 0 := by
    rw [hγdef, lowerUnip_apply_one_zero]
    push_cast
    exact Dvd.intro _ (mul_assoc _ _ _).symm
  refine (thetaKProd_slash_eq N hD hN z).trans ?_
  have hγ : γ ∈ Gamma1 D.natAbs := by
    rw [Gamma1_mem]
    refine ⟨by simp [hγdef], by simp [hγdef], ?_⟩
    rw [hγdef, lowerUnip_apply_one_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨t, rfl⟩ := hq₂N
    rw [hq]
    push_cast
    exact ⟨(t : ℤ) * (c.val : ℤ), by ring⟩
  have h1 := SlashInvariantFormClass.slash_action_eq (thetaK hD) (mapGL ℝ γ)
    (Subgroup.mem_map_of_mem _ hγ)
  have h1z : ((⇑(thetaK hD) : ℍ → ℂ) ∣[(1 : ℤ)] γ) z = thetaK hD z := by
    change ((⇑(thetaK hD) : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) z = _
    rw [h1]
  rw [h1z]
  refine congrArg (fun δ : SL(2, ℤ) ↦ thetaK hD z *
    ((⇑(thetaK hD) : ℍ → ℂ) ∣[(1 : ℤ)] δ) (TauCeti.scaleGL N • z)) ?_
  apply Subtype.ext
  ext i j
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  fin_cases i <;> fin_cases j
  · rfl
  · change (N : ℤ) * γ 0 1 = 0
    simp [hγdef]
  · change γ 1 0 / (N : ℤ) = ((q₁ * c.val : ℕ) : ℤ)
    rw [hγdef, lowerUnip_apply_one_zero]
    push_cast
    rw [mul_assoc, Int.mul_ediv_cancel_left _ hN0]
  · rfl

/-- For `N = e·q₂`: `e(N z / q₂) = e(z)^e`. -/
theorem qParam_scaleGL_eq_pow_of_eq {N e q₂ : ℕ} [NeZero N] [NeZero q₂] (hNe : N = e * q₂)
    (z : ℍ) :
    Function.Periodic.qParam (q₂ : ℝ) ((TauCeti.scaleGL N • z : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (z : ℂ) ^ e := by
  rw [TauCeti.coe_scaleGL_smul, Function.Periodic.qParam, Function.Periodic.qParam,
    ← Complex.exp_nat_mul]
  congr 1
  have h0 : (q₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q₂)
  rw [hNe]
  push_cast
  field_simp

end Trace

/-! ### Tunnell's classes at level `32` -/

/-- `[Γ₀(2^a n) : Γ₀(2^b n)] = 2^(b−a)` for odd `n` and `1 ≤ a ≤ b`. -/
theorem relIndex_Gamma0_two_pow_mul {n a b : ℕ} [NeZero n] (hn : n % 2 = 1) (ha : 0 < a)
    (hab : a ≤ b) :
    (Gamma0 (2 ^ b * n)).relIndex (Gamma0 (2 ^ a * n)) = 2 ^ (b - a) := by
  have hcop : ∀ k, Nat.Coprime (2 ^ k) n := fun k ↦
    Nat.Coprime.pow_left k ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega))
  have h := Subgroup.relIndex_mul_index
    (Gamma0_le_Gamma0_of_dvd (Nat.mul_dvd_mul_right (pow_dvd_pow 2 hab) n))
  rw [Gamma0_index_mul_of_coprime (hcop a), Gamma0_index_mul_of_coprime (hcop b),
    Gamma0_prime_power_index 2 Nat.prime_two a ha,
    Gamma0_prime_power_index 2 Nat.prime_two b (by omega)] at h
  have hidx : 0 < (Gamma0 n).index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hpow : 2 ^ (b - 1) = 2 ^ (b - a) * 2 ^ (a - 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow] at h
  refine Nat.eq_of_mul_eq_mul_right
    (show 0 < 2 ^ (a - 1) * (2 + 1) * (Gamma0 n).index by positivity) ?_
  rw [h]
  ring

/-- **The Petersson product with a trace taken in two steps**: for `N₁ ∣ N₂ ∣ M`, a cusp form
`f` of level `N₁` and a form `g` of level `M`, `⟨f, tr_{N₂ → N₁}(tr_{M → N₂} g)⟩ = ⟨f, tr_{M → N₁} g⟩`. -/
theorem peterssonInnerCosetsMF_traceMF_traceMF {k : ℤ} {N₁ N₂ M : ℕ} [NeZero N₁] [NeZero N₂]
    [NeZero M] (h₁ : N₁ ∣ N₂) (h₂ : N₂ ∣ M) (f : CuspForm ((Gamma0 N₁).map (mapGL ℝ)) k)
    (g : ModularForm ((Gamma0 M).map (mapGL ℝ)) k) :
    peterssonInnerCosetsMF f (traceMF N₁ N₂ h₁ (traceMF N₂ M h₂ g)) =
      peterssonInnerCosetsMF f (traceMF N₁ M (h₁.trans h₂) g) := by
  rw [peterssonInnerCosetsMF_traceMF_right, peterssonInnerCosetsMF_traceMF_right,
    peterssonInnerCosetsMF_traceMF_right]
  rfl

end TauTrack.GrossZagier.TunnellClasses
