
import TauTrack.GrossZagier.GrossTraceAllD


/-!
`RankinSelbergOne.petersson_trace_eq_central_L_product` holds for every level `N` and every
negative fundamental discriminant `D`; the evaluation of the trace
`tr_{N|D| → N}(Θ_K · E₁^{(N, D)})` in `GrossTraceAllD.lean` assumes `gcd(N, D) = 1`. This file
evaluates the trace in the opposite case, `|D| ∣ N` with every prime of `N` dividing `D`
(for instance `N = 32`, `D = −4` or `D = −8`).

* `traceMF_apply_of_relIndex`: if `[Γ₀(N) : Γ₀(N q)] = q`, the trace `Γ₀(N q) → Γ₀(N)` is the sum
  of the slashes by the `q` matrices `[1, 0; N c, 1]`, `c mod q`.
* `sum_thetaKCoeff_lowerUnip`, `hasSum_sum_thetaK_slash_lowerUnip`: the sum over `c mod |D|` of
  `Θ_K ∣ [1, 0; c, 1]` at `w` has the `q^{1/|D|}`-expansion `Σ r_K(n) e(n w / |D|)`, that is, it
  is `Θ_K(w / |D|)`.
* `thetaKE1Prod_apply_of_radical`: if every prime of `N` divides `D`, then
  `E₁^{(N, D)}(z) = N · Θ_K(N z)`.
* `traceMF_thetaKE1Prod_apply`, `qExpansion_traceMF_thetaKE1Prod_coeff`: for `N = e·|D|`, the
  trace is `N · Θ_K(z) · Θ_K(e z)`, stated through its `q`-expansion: the `k`-th coefficient is
  `N · Σ_j a(k − e j) · a(j)`, `a` the coefficients of `Θ_K`.
-/

open Complex ModularForm UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossTraceAllD
open TauTrack.GrossZagier.GrossTraceLocal
open scoped MatrixGroups

namespace TauTrack.CentralValue32

/-! ### Lower unipotent matrices and the coset decomposition of the trace -/

/-- The lower unipotent matrix `[1, 0; c, 1]`. -/
def lowerUnip {R : Type*} [CommRing R] (c : R) : SL(2, R) :=
  ⟨!![1, 0; c, 1], by simp [Matrix.det_fin_two]⟩

@[simp] theorem lowerUnip_apply_zero_zero {R : Type*} [CommRing R] (c : R) :
    lowerUnip c 0 0 = 1 := rfl
@[simp] theorem lowerUnip_apply_zero_one {R : Type*} [CommRing R] (c : R) :
    lowerUnip c 0 1 = 0 := rfl
@[simp] theorem lowerUnip_apply_one_zero {R : Type*} [CommRing R] (c : R) :
    lowerUnip c 1 0 = c := rfl
@[simp] theorem lowerUnip_apply_one_one {R : Type*} [CommRing R] (c : R) :
    lowerUnip c 1 1 = 1 := rfl

/-- `[1, 0; c, 1]·[1, 0; d, 1] = [1, 0; c + d, 1]`. -/
theorem lowerUnip_mul {R : Type*} [CommRing R] (c d : R) :
    lowerUnip c * lowerUnip d = lowerUnip (c + d) := by
  apply Subtype.ext
  change (!![1, 0; c, 1] : Matrix (Fin 2) (Fin 2) R) * !![1, 0; d, 1] = !![1, 0; c + d, 1]
  rw [Matrix.mul_fin_two]
  simp [add_comm]

/-- `[1, 0; c, 1]⁻¹ = [1, 0; −c, 1]`. -/
theorem lowerUnip_inv {R : Type*} [CommRing R] (c : R) :
    (lowerUnip c)⁻¹ = lowerUnip (-c) := by
  rw [inv_eq_iff_mul_eq_one, lowerUnip_mul, add_neg_cancel]
  apply Subtype.ext
  change (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) = 1
  exact Matrix.one_fin_two.symm

/-- `[1, 0; c, 1] ∈ Γ₀(M)` exactly when `M ∣ c`. -/
theorem lowerUnip_mem_Gamma0_iff (M : ℕ) (c : ℤ) :
    lowerUnip c ∈ Gamma0 M ↔ (M : ℤ) ∣ c := by
  rw [Gamma0_mem, lowerUnip_apply_one_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma isFiniteRelIndex_Gamma0_map_of_dvd {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M) :
    ((Gamma0 M).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 N).map (mapGL ℝ)) := by
  have hle := Gamma0_le_Gamma0_of_dvd hNM
  have : (Gamma0 M).IsFiniteRelIndex (Gamma0 N) :=
    ⟨fun h ↦ Subgroup.FiniteIndex.index_ne_zero (H := Gamma0 M)
      (by rw [← Subgroup.relIndex_mul_index hle, h, zero_mul])⟩
  exact this.map (mapGL ℝ)

/-- Coset decomposition of the trace `Γ₀(N q) → Γ₀(N)` when `[Γ₀(N) : Γ₀(N q)] = q`. -/
theorem traceMF_apply_of_relIndex {N q : ℕ} [NeZero N] [NeZero q] {k : ℤ}
    (hrel : (Gamma0 (N * q)).relIndex (Gamma0 N) = q)
    (h : ModularForm ((Gamma0 (N * q)).map (mapGL ℝ)) k) (z : ℍ) :
    (traceMF N (N * q) (dvd_mul_right N q) h) z =
      ∑ c : ZMod q, ((⇑h : ℍ → ℂ) ∣[k] lowerUnip ((N : ℤ) * (c.val : ℤ))) z := by
  classical
  have := isFiniteRelIndex_Gamma0_map_of_dvd (dvd_mul_right N q)
  let 𝒢 := (Gamma0 N).map (mapGL ℝ)
  let ℋ := (Gamma0 (N * q)).map (mapGL ℝ)
  let _ := Fintype.ofFinite (𝒢 ⧸ ℋ.subgroupOf 𝒢)
  let φ : ZMod q → 𝒢 ⧸ ℋ.subgroupOf 𝒢 := fun c ↦
    QuotientGroup.mk (⟨mapGL ℝ (lowerUnip (-((N : ℤ) * (c.val : ℤ)))),
      Subgroup.mem_map_of_mem _ ((lowerUnip_mem_Gamma0_iff N _).mpr
        (dvd_neg.mpr (dvd_mul_right _ _)))⟩ : 𝒢)
  have hinj : Function.Injective φ := by
    intro c c' hcc
    simp only [φ] at hcc
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hcc
    obtain ⟨γ, hγ, hγeq⟩ := hcc
    have hγ' : γ = lowerUnip ((N : ℤ) * (c.val : ℤ) - (N : ℤ) * (c'.val : ℤ)) := by
      apply mapGL_injective (S := ℝ)
      rw [hγeq]
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv, ← map_inv, ← map_mul]
      rw [lowerUnip_inv, lowerUnip_mul]
      congr 2
      ring
    rw [SetLike.mem_coe, hγ', lowerUnip_mem_Gamma0_iff] at hγ
    have hq : (q : ℤ) ∣ (c.val : ℤ) - (c'.val : ℤ) := by
      rw [Nat.cast_mul, ← mul_sub] at hγ
      exact (mul_dvd_mul_iff_left (by exact_mod_cast NeZero.ne N)).mp hγ
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub (c'.val : ℤ) (c.val : ℤ) q).mpr hq
    simpa using this.symm
  have hcard : Nat.card (𝒢 ⧸ ℋ.subgroupOf 𝒢) = Nat.card (ZMod q) := by
    rw [Nat.card_zmod]
    change ℋ.relIndex 𝒢 = q
    rw [Subgroup.relIndex_map_map_of_injective _ _ mapGL_injective, hrel]
  have hbij : Function.Bijective φ :=
    (Nat.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard.symm⟩
  change (ModularForm.trace 𝒢 h) z = _
  rw [ModularForm.coe_trace, Finset.sum_apply]
  rw [← Function.Bijective.sum_comp hbij]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [φ]
  rw [SlashInvariantForm.quotientFunc_mk]
  simp only [← map_inv, lowerUnip_inv, neg_neg]
  rfl

/-! ### The sum of `Θ_K ∣ [1, 0; c, 1]` over `c mod |D|` -/

/-- The local factors `localF` at `[1, 0; c, 1]`, summed over `c mod q`, give the Gauss sum
`Σ_l χ(l)·e(k l / q)`. -/
theorem sum_localF_lowerUnip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (r k : ℕ) :
    ∑ c : ZMod q, localF q χ (lowerUnip c) r k =
      ∑ l : ZMod q, χ l * ZMod.stdAddChar ((k : ZMod q) * l) := by
  simp only [localF]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  have hv : ∀ c : ZMod q,
      charWeightOne q χ (![(r : ZMod q), l] ᵥ* (lowerUnip c : Matrix (Fin 2) (Fin 2) (ZMod q))) =
        if (r : ZMod q) + l * c = 0 then χ l else 0 := by
    intro c
    simp [charWeightOne, lowerUnip, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  simp only [hv]
  by_cases hl : IsUnit l
  · obtain ⟨u, rfl⟩ := hl
    rw [Finset.sum_eq_single (-(((u⁻¹ : (ZMod q)ˣ) : ZMod q) * (r : ZMod q)))]
    · simp
    · intro c _ hc
      rw [ite_eq_right_iff]
      intro h
      exfalso
      apply hc
      have : (u : ZMod q) * c = -(r : ZMod q) := by linear_combination h
      calc c = ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((u : ZMod q) * c) := by simp
        _ = _ := by rw [this]; ring
    · simp
  · simp [MulChar.map_nonunit χ hl]

/-- A ring homomorphism `f` sends `[1, 0; c, 1]` to `[1, 0; f c, 1]`. -/
theorem map_lowerUnip {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c : R) :
    Matrix.SpecialLinearGroup.map f (lowerUnip c) = lowerUnip (f c) := by
  apply Subtype.ext
  change (!![1, 0; c, 1] : Matrix (Fin 2) (Fin 2) R).map f = !![1, 0; f c, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

section ThetaLocal

variable {D : ℤ} [NeZero D.natAbs]

omit [NeZero D.natAbs] in
/-- `χ_D` is quadratic: `χ_D⁻¹ = χ_D`. -/
theorem chiD_inv_eq_self (hD : Int.IsFundamentalDiscr D) : (chiD hD)⁻¹ = chiD hD := by
  ext x
  simp only [MulChar.inv_apply]
  have hsq := TauCeti.Multiquadratic.fundamentalDiscriminantChar_isQuadratic hD x
  have hcoe : chiD hD x =
      (TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD x : ℂ) := rfl
  rw [hcoe]
  rcases hsq with h0 | h1 | hm1
  · simp [h0]
  · simp [h1]
  · simp [hm1]

/-- `χ_D ≠ 1` for a negative fundamental discriminant `D` (`χ_D(−1) = −1`). -/
theorem chiD_ne_one (hD_neg : D < 0) (hD : Int.IsFundamentalDiscr D) : chiD hD ≠ 1 := by
  intro h
  have hodd := chiD_odd_of_neg hD_neg hD
  rw [DirichletCharacter.Odd, h, MulChar.one_apply (isUnit_one.neg)] at hodd
  norm_num at hodd

/-- The coefficients of `Θ_K ∣ [1, 0; c, 1]`, summed over `c mod |D|`, are those of `Θ_K`. -/
theorem sum_thetaKCoeff_lowerUnip (hD_neg : D < 0) (hD : Int.IsFundamentalDiscr D) (n : ℕ) :
    ∑ c : ZMod D.natAbs, thetaKCoeff hD (lowerUnip c) n = (qExpansion 1 (thetaK hD)).coeff n := by
  have hprim : (chiD hD).IsPrimitive :=
    TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast hD
  have hG : gaussSum (chiD hD) ZMod.stdAddChar ≠ 0 := by
    rw [TauTrack.ShimuraKohnen.gaussSum_chiD hD hD_neg]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
      (Nat.cast_pos.mpr (NeZero.pos D.natAbs)))) Complex.I_ne_zero
  rcases eq_or_ne n 0 with rfl | hn
  · rw [qExpansion_thetaK_coeff_zero hD_neg hD]
    simp only [thetaKCoeff, ↓reduceIte, thetaKConstCoeff, lowerUnip_apply_one_zero,
      lowerUnip_apply_one_one, map_one]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
      MulChar.sum_eq_zero_of_ne_one (chiD_ne_one hD_neg hD)]
    simp [thetaKConstTerm]
  · rw [qExpansion_thetaK_coeff hD_neg hD hn, rK]
    simp only [thetaKCoeff, hn, ↓reduceIte]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [sum_localF_lowerUnip]
    have hgs : ∀ k : ℕ, ∑ l : ZMod D.natAbs, chiD hD l * ZMod.stdAddChar ((k : ZMod D.natAbs) * l) =
        chiD hD (k : ZMod D.natAbs) * gaussSum (chiD hD) ZMod.stdAddChar := by
      intro k
      have h := gaussSum_mulShift_of_isPrimitive (ZMod.stdAddChar (N := D.natAbs)) hprim
        (k : ZMod D.natAbs)
      rw [chiD_inv_eq_self hD] at h
      rw [← h]
      rfl
    simp only [hgs]
    rw [← Finset.sum_mul, ← mul_assoc, mul_comm _ (∑ _ ∈ _, _), mul_assoc, inv_mul_cancel₀ hG,
      mul_one]
    exact Nat.sum_div_divisors n fun d ↦ chiD hD (d : ZMod D.natAbs)

/-- `Σ_{c mod |D|} Θ_K ∣ [1, 0; c, 1] (w) = Θ_K(w/|D|)`, as a `q`-series in `e(w/|D|)`. -/
theorem hasSum_sum_thetaK_slash_lowerUnip (hD_neg : D < 0) (hD : Int.IsFundamentalDiscr D)
    (w : ℍ) :
    HasSum
      (fun n : ℕ ↦ (qExpansion 1 (thetaK hD)).coeff n *
        Function.Periodic.qParam (D.natAbs : ℝ) (w : ℂ) ^ n)
      (∑ c : ZMod D.natAbs,
        ((⇑(thetaK hD) : ℍ → ℂ) ∣[(1 : ℤ)] lowerUnip ((c.val : ℕ) : ℤ)) w) := by
  have h := hasSum_sum (s := Finset.univ) fun (c : ZMod D.natAbs) _ ↦
    thetaK_slash_hasSum hD_neg hD (lowerUnip ((c.val : ℕ) : ℤ)) w
  refine h.congr_fun fun n ↦ ?_
  rw [← sum_thetaKCoeff_lowerUnip hD_neg hD n, Finset.sum_mul,
    ← Equiv.sum_comp (Equiv.neg (ZMod D.natAbs))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [lowerUnip_inv, map_lowerUnip]
  simp

end ThetaLocal

/-! ### The trace of `Θ_K · E₁^{(N, D)}` -/

section Trace

variable {D : ℤ} [NeZero D.natAbs]

/-- When every prime of `N` divides `D`, `Θ_K · E₁^{(N, D)} = N·Θ_K(z)·Θ_K(N z)`. -/
theorem thetaKE1Prod_apply_of_radical {N : ℕ} [NeZero N] (hD : Int.IsFundamentalDiscr D)
    (hrad : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ D.natAbs) (z : ℍ) :
    thetaKE1Prod N hD z = (N : ℂ) * (thetaK hD z * thetaK hD (TauCeti.scaleGL N • z)) := by
  rw [coe_thetaKE1Prod, E1ND_apply]
  rw [Finset.sum_eq_single ⟨1, Nat.one_mem_divisors.mpr (NeZero.ne N)⟩]
  · simp only [Nat.div_one]
    simp
    ring
  · intro t _ ht
    have ht1 : (t : ℕ) ≠ 1 := fun h ↦ ht (Subtype.ext h)
    obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd ht1
    have hpD : p ∣ D.natAbs := hrad p hp (hpt.trans (Nat.dvd_of_mem_divisors t.2))
    have hnu : ¬ IsUnit ((t : ℕ) : ZMod D.natAbs) := by
      rw [ZMod.isUnit_iff_coprime]
      intro hcop
      exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hpt hpD)
    rw [MulChar.map_nonunit _ hnu]
    simp
  · simp

/-- The trace `Γ₀(N|D|) → Γ₀(N)` of `Θ_K(z)·Θ_K(N z)` is
`Θ_K(z) · Σ_{c mod |D|} (Θ_K ∣ [1, 0; c, 1])(N z)`. -/
theorem traceMF_thetaKProd_apply {N : ℕ} [NeZero N] (hD : Int.IsFundamentalDiscr D)
    (hDN : D.natAbs ∣ N)
    (hrel : (Gamma0 (N * D.natAbs)).relIndex (Gamma0 N) = D.natAbs) (z : ℍ) :
    (traceMF N (N * D.natAbs) (dvd_mul_right N D.natAbs) (thetaKProd N hD)) z =
      thetaK hD z * ∑ c : ZMod D.natAbs,
        ((⇑(thetaK hD) : ℍ → ℂ) ∣[(1 : ℤ)] lowerUnip ((c.val : ℕ) : ℤ))
          (TauCeti.scaleGL N • z) := by
  rw [traceMF_apply_of_relIndex hrel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hN : (N : ℤ) ∣ (lowerUnip ((N : ℤ) * (c.val : ℤ))) 1 0 := by
    rw [lowerUnip_apply_one_zero]; exact dvd_mul_right _ _
  have h2 := thetaKProd_slash_eq N hD hN z
  refine h2.trans ?_
  have hγ : lowerUnip ((N : ℤ) * (c.val : ℤ)) ∈ Gamma1 D.natAbs := by
    rw [Gamma1_mem]
    refine ⟨by simp, by simp, ?_⟩
    rw [lowerUnip_apply_one_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Dvd.dvd.mul_right (by exact_mod_cast hDN) _
  have h1 := SlashInvariantFormClass.slash_action_eq (thetaK hD)
    (mapGL ℝ (lowerUnip ((N : ℤ) * (c.val : ℤ)))) (Subgroup.mem_map_of_mem _ hγ)
  have h1z : ((⇑(thetaK hD) : ℍ → ℂ) ∣[(1 : ℤ)] lowerUnip ((N : ℤ) * (c.val : ℤ))) z =
      thetaK hD z := by
    change ((⇑(thetaK hD) : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ (lowerUnip ((N : ℤ) * (c.val : ℤ)))) z = _
    rw [h1]
  rw [h1z]
  refine congrArg (fun γ : SL(2, ℤ) ↦ thetaK hD z *
    ((⇑(thetaK hD) : ℍ → ℂ) ∣[(1 : ℤ)] γ) (TauCeti.scaleGL N • z)) ?_
  apply Subtype.ext
  ext i j
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  fin_cases i <;> fin_cases j
  · rfl
  · change (N : ℤ) * (lowerUnip ((N : ℤ) * (c.val : ℤ))) 0 1 = 0
    simp
  · change (lowerUnip ((N : ℤ) * (c.val : ℤ))) 1 0 / (N : ℤ) = (c.val : ℤ)
    rw [lowerUnip_apply_one_zero, Int.mul_ediv_cancel_left _ hN0]
  · rfl

/-- The trace of `Θ_K · E₁^{(N, D)}` when every prime of `N` divides `D`. -/
theorem traceMF_thetaKE1Prod_apply {N : ℕ} [NeZero N] (hD : Int.IsFundamentalDiscr D)
    (hDN : D.natAbs ∣ N) (hrad : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ D.natAbs)
    (hrel : (Gamma0 (N * D.natAbs)).relIndex (Gamma0 N) = D.natAbs) (z : ℍ) :
    (traceMF N (N * D.natAbs) (dvd_mul_right N D.natAbs) (thetaKE1Prod N hD)) z =
      (N : ℂ) * (thetaK hD z * ∑ c : ZMod D.natAbs,
        ((⇑(thetaK hD) : ℍ → ℂ) ∣[(1 : ℤ)] lowerUnip ((c.val : ℕ) : ℤ))
          (TauCeti.scaleGL N • z)) := by
  have hcoe : (⇑(thetaKE1Prod N hD) : ℍ → ℂ) = (N : ℂ) • ⇑(thetaKProd N hD) := by
    funext τ
    rw [thetaKE1Prod_apply_of_radical hD hrad, Pi.smul_apply, coe_thetaKProd, smul_eq_mul]
  rw [← traceMF_thetaKProd_apply hD hDN hrel, traceMF_apply_of_relIndex hrel,
    traceMF_apply_of_relIndex hrel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [hcoe, ModularForm.SL_smul_slash]
  rfl

/-- The Fourier coefficients of `Θ_K` grow at most linearly. -/
theorem norm_thetaK_coeff_le (hD_neg : D < 0) (hD : Int.IsFundamentalDiscr D) (n : ℕ) :
    ‖(qExpansion 1 (thetaK hD)).coeff n‖ ≤ ‖(qExpansion 1 (thetaK hD)).coeff 0‖ + n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [qExpansion_thetaK_coeff hD_neg hD hn, rK]
  calc ‖∑ d ∈ n.divisors, chiD hD d‖
      ≤ ∑ d ∈ n.divisors, ‖chiD hD d‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := Finset.sum_le_sum fun d _ ↦ DirichletCharacter.norm_le_one _ _
    _ = (n.divisors.card : ℝ) := by simp
    _ ≤ (n : ℝ) := by exact_mod_cast Nat.card_divisors_le_self n
    _ ≤ _ := le_add_of_nonneg_left (norm_nonneg _)

/-- The `q`-series of `Θ_K` converges absolutely for `‖q‖ < 1`. -/
theorem summable_norm_thetaK_coeff_mul_pow (hD_neg : D < 0) (hD : Int.IsFundamentalDiscr D)
    {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(qExpansion 1 (thetaK hD)).coeff n * q ^ n‖ := by
  set C := ‖(qExpansion 1 (thetaK hD)).coeff 0‖
  have hbase : Summable (fun n : ℕ ↦ (C + n) * ‖q‖ ^ n) := by
    have hs1 : Summable (fun n : ℕ ↦ (n : ℝ) * ‖q‖ ^ n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa using hq)
    have hs0 : Summable (fun n : ℕ ↦ ‖q‖ ^ n) := summable_geometric_of_lt_one (norm_nonneg _) hq
    refine ((hs0.mul_left C).add hs1).congr fun n ↦ ?_
    ring
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbase
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_thetaK_coeff_le hD_neg hD n) (pow_nonneg (norm_nonneg _) n)

/-- The product of two absolutely convergent series, with terms collected along `n + e·j = k`. -/
theorem hasSum_mul_scale (e : ℕ) [NeZero e] (a b : ℕ → ℂ)
    (ha : Summable fun n ↦ ‖a n‖) (hb : Summable fun n ↦ ‖b n‖)
    {L₁ L₂ : ℂ} (h₁ : HasSum a L₁) (h₂ : HasSum b L₂) :
    HasSum (fun k : ℕ ↦ ∑ j ∈ Finset.range (k / e + 1), a (k - e * j) * b j) (L₁ * L₂) := by
  have hprod_sum : Summable (fun p : ℕ × ℕ ↦ a p.1 * b p.2) :=
    summable_mul_of_summable_norm ha hb
  have hprod : HasSum (fun p : ℕ × ℕ ↦ a p.1 * b p.2) (L₁ * L₂) := by
    rw [← h₁.tsum_eq, ← h₂.tsum_eq, tsum_mul_tsum_of_summable_norm ha hb]
    exact hprod_sum.hasSum
  let E : ((k : ℕ) × ↥(Finset.range (k / e + 1))) ≃ ℕ × ℕ :=
    { toFun := fun p ↦ (p.1 - e * p.2.1, p.2.1)
      invFun := fun r ↦ ⟨r.1 + e * r.2, ⟨r.2, Finset.mem_range.mpr (by
        rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (NeZero.pos e), mul_comm r.2 e]
        exact Nat.le_add_left _ _)⟩⟩
      left_inv := fun ⟨k, ⟨n₂, hn₂⟩⟩ ↦ by
        have hle : e * n₂ ≤ k := by
          have := (Nat.le_div_iff_mul_le (NeZero.pos e)).mp
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₂))
          linarith [mul_comm n₂ e]
        ext
        · exact Nat.sub_add_cancel hle
        · rfl
      right_inv := fun ⟨n₁, n₂⟩ ↦ by
        ext <;> simp }
  have hprod_sigma : HasSum
      (fun p : (k : ℕ) × ↥(Finset.range (k / e + 1)) ↦ a (p.1 - e * p.2.1) * b p.2.1)
      (L₁ * L₂) :=
    (E.hasSum_iff).mpr hprod
  have hinner : ∀ k : ℕ, HasSum
      (fun j : ↥(Finset.range (k / e + 1)) ↦ a (k - e * j.1) * b j.1)
      (∑ j ∈ Finset.range (k / e + 1), a (k - e * j) * b j) := by
    intro k
    rw [← Finset.sum_attach (Finset.range (k / e + 1)) (fun j ↦ a (k - e * j) * b j),
      ← Finset.sum_coe_sort_eq_attach]
    exact hasSum_fintype _
  exact hprod_sigma.sigma hinner

/-- `(Σ a_n qⁿ)·(Σ b_n q^{e n}) = Σ_k (Σ_j a_{k − e j} b_j) q^k` for absolutely convergent
series. -/
theorem hasSum_mul_scale_pow (e : ℕ) [NeZero e] (a b : ℕ → ℂ) (q : ℂ)
    (ha : Summable fun n ↦ ‖a n * q ^ n‖) (hb : Summable fun n ↦ ‖b n * q ^ (e * n)‖)
    {L₁ L₂ : ℂ} (h₁ : HasSum (fun n ↦ a n * q ^ n) L₁)
    (h₂ : HasSum (fun n ↦ b n * q ^ (e * n)) L₂) :
    HasSum (fun k : ℕ ↦ (∑ j ∈ Finset.range (k / e + 1), a (k - e * j) * b j) * q ^ k)
      (L₁ * L₂) := by
  refine (hasSum_mul_scale e _ _ ha hb h₁ h₂).congr_fun fun k ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : e * j ≤ k := by
    have := (Nat.le_div_iff_mul_le (NeZero.pos e)).mp
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    linarith [mul_comm j e]
  have hpow : q ^ (k - e * j) * q ^ (e * j) = q ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  linear_combination (-(a (k - e * j) * b j)) * hpow

/-- For `N = e·|D|`: `e(N z / |D|) = e(z)^e`. -/
theorem qParam_scaleGL_eq_pow {N e : ℕ} [NeZero N] (hNe : N = e * D.natAbs) (z : ℍ) :
    Function.Periodic.qParam (D.natAbs : ℝ) ((TauCeti.scaleGL N • z : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (z : ℂ) ^ e := by
  rw [TauCeti.coe_scaleGL_smul, Function.Periodic.qParam, Function.Periodic.qParam,
    ← Complex.exp_nat_mul]
  congr 1
  have hD0 : (D.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D.natAbs)
  rw [hNe]
  push_cast
  field_simp

/-- `‖e(z)‖ < 1` on the upper half-plane. -/
theorem qParam_one_norm_lt_one (z : ℍ) : ‖Function.Periodic.qParam 1 (z : ℂ)‖ < 1 := by
  simp only [Function.Periodic.qParam, Complex.norm_exp, Real.exp_lt_one_iff]
  have him : 0 < (z : ℂ).im := z.im_pos
  have hre : (2 * ↑Real.pi * Complex.I * (z : ℂ) / ((1 : ℝ) : ℂ)).re =
      -(2 * Real.pi * (z : ℂ).im) := by
    simp [Complex.mul_re]
  rw [hre]
  have hpos : 0 < 2 * Real.pi * (z : ℂ).im := by positivity
  linarith

/-- The `q`-expansion of the trace of `Θ_K · E₁^{(N, D)}` (`N = e·|D|`, every prime of `N`
dividing `D`) is `N` times the Cauchy product of the `q`-expansions of `Θ_K(z)` and
`Θ_K(e z)`. -/
theorem qExpansion_traceMF_thetaKE1Prod_coeff {N e : ℕ} [NeZero N] [NeZero e] (hD_neg : D < 0)
    (hD : Int.IsFundamentalDiscr D) (hNe : N = e * D.natAbs)
    (hrad : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ D.natAbs)
    (hrel : (Gamma0 (N * D.natAbs)).relIndex (Gamma0 N) = D.natAbs) (k : ℕ) :
    (qExpansion 1
      (traceMF N (N * D.natAbs) (dvd_mul_right N D.natAbs) (thetaKE1Prod N hD))).coeff k =
      (N : ℂ) * ∑ j ∈ Finset.range (k / e + 1),
        (qExpansion 1 (thetaK hD)).coeff (k - e * j) * (qExpansion 1 (thetaK hD)).coeff j := by
  set T := traceMF N (N * D.natAbs) (dvd_mul_right N D.natAbs) (thetaKE1Prod N hD)
  have hana : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 ⇑T) 0 :=
    _root_.ModularFormClass.analyticAt_cuspFunction_zero T one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map N)
  have hhas : ∀ z : ℍ, HasSum (fun k : ℕ ↦
      ((N : ℂ) * ∑ j ∈ Finset.range (k / e + 1),
        (qExpansion 1 (thetaK hD)).coeff (k - e * j) * (qExpansion 1 (thetaK hD)).coeff j) •
        Function.Periodic.qParam 1 (z : ℂ) ^ k) (T z) := by
    intro z
    have hq := qParam_one_norm_lt_one z
    have h1 := ModularForm.hasSum_qExpansion (f := thetaK hD) one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map D.natAbs) z
    have h2 := hasSum_sum_thetaK_slash_lowerUnip hD_neg hD (TauCeti.scaleGL N • z)
    rw [qParam_scaleGL_eq_pow hNe z] at h2
    simp only [← pow_mul] at h2
    have hs1 := summable_norm_thetaK_coeff_mul_pow hD_neg hD hq
    have hs2 : Summable fun n : ℕ ↦ ‖(qExpansion 1 (thetaK hD)).coeff n *
        Function.Periodic.qParam 1 (z : ℂ) ^ (e * n)‖ := by
      have hqe : ‖Function.Periodic.qParam 1 (z : ℂ) ^ e‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hq (NeZero.ne e)
      refine (summable_norm_thetaK_coeff_mul_pow hD_neg hD hqe).congr fun n ↦ ?_
      rw [pow_mul]
    have hmul := (hasSum_mul_scale_pow e _ _ _ hs1 hs2 h1 h2).mul_left (N : ℂ)
    rw [show T z = _ from traceMF_thetaKE1Prod_apply hD (Dvd.intro_left e hNe.symm) hrad hrel z]
    refine hmul.congr_fun fun k ↦ ?_
    rw [smul_eq_mul, mul_assoc]
  exact (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos hana hhas k).symm

end Trace

end TauTrack.CentralValue32
