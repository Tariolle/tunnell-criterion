
import TauTrack.GrossZagier.TunnellClassesLocal
import TauTrack.GrossZagier.TunnellClassesTwoPart

set_option maxHeartbeats 1600000


/-!
Let `D = D₂·D_o` be a negative fundamental discriminant, `D₂` and `D_o` fundamental and coprime,
`|D₂| > 1`. For `γ ∈ SL₂(ℤ)` whose lower left entry is divisible by `|D₂|` the Fourier
coefficients of `Θ_K ∣ γ` (`GrossTraceAllD.thetaKCoeff`) factor as `χ_{D₂}(d)` times a function
`oddCoeff` of `γ⁻¹ mod |D_o|` alone. This file contains

* general tools: the trace `Γ₀(L b) → Γ₀(L)`, `gcd(L, b) = 1`, as an average over `SL₂(ℤ/b)`
  (`traceMF_apply_eq_avg`), the passage from an expansion in `e(z/q)` to the `q`-expansion
  (`qExpansion_one_coeff_of_hasSum_width`), the conjugate `conjScale` of `γ` by `diag(N, 1)`;
* `thetaKCoeff_map_eq_oddCoeff`: the factorisation of the coefficients;
* `oddCoeff_of_apply_one_zero`: at an upper triangular matrix `oddCoeff` is `χ_{D_o}(d)` times
  the coefficients of `Θ_K(|D| z)` in `e(z/|D|)` (`thetaHat`);
* `oddAvg_of_eq_zero`, `oddAvg_eq_genusTermTw`: the averages over `SL₂(ℤ/|D_o|)` of products of
  two coefficients, which are the boundary and the interior terms of formula (F).
-/

open Complex ModularForm UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossTraceAllD
open TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.CentralValue32
open scoped MatrixGroups

namespace TauTrack.GrossZagier.TunnellClasses

/-! ## General tools -/

section Tools

theorem isFiniteRelIndex_Gamma0_map_dvd {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ∣ M) :
    ((Gamma0 M).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma0 N).map (mapGL ℝ)) := by
  have hle := Gamma0_le_Gamma0_of_dvd hNM
  have : (Gamma0 M).IsFiniteRelIndex (Gamma0 N) :=
    ⟨fun h ↦ Subgroup.FiniteIndex.index_ne_zero (H := Gamma0 M)
      (by rw [← Subgroup.relIndex_mul_index hle, h, zero_mul])⟩
  exact this.map (mapGL ℝ)

/-- The trace `Γ₀(L b) → Γ₀(L)`, `gcd(L, b) = 1`, as an average over `SL₂(ℤ/b)`. -/
theorem traceMF_apply_eq_avg {L b : ℕ} [NeZero L] [NeZero b] {k : ℤ} (hLb : Nat.Coprime L b)
    (g : ModularForm ((Gamma0 (L * b)).map (mapGL ℝ)) k) (z : ℍ) :
    (traceMF L (L * b) (dvd_mul_right L b) g) z =
      ((b : ℂ) * (Nat.totient b : ℂ))⁻¹ *
        ∑ A : SL(2, ZMod b),
          ((⇑g : ℍ → ℂ) ∣[k] (Classical.choose (gamma0ModHom_surjective hLb A⁻¹)).1⁻¹) z := by
  classical
  have := isFiniteRelIndex_Gamma0_map_dvd (dvd_mul_right L b)
  let _ := Fintype.ofFinite (((Gamma0 L).map (mapGL ℝ)) ⧸
    ((Gamma0 (L * b)).map (mapGL ℝ)).subgroupOf ((Gamma0 L).map (mapGL ℝ)))
  change (ModularForm.trace ((Gamma0 L).map (mapGL ℝ)) g) z = _
  rw [ModularForm.coe_trace, Finset.sum_apply]
  have hinv : ∀ {γ₁ γ₂ : Gamma0 L}, gamma0ModHom L b γ₁ = gamma0ModHom L b γ₂ →
      ((⇑g : ℍ → ℂ) ∣[k] γ₁.1⁻¹) z = ((⇑g : ℍ → ℂ) ∣[k] γ₂.1⁻¹) z := by
    intro γ₁ γ₂ h
    have hβ_mem : γ₁.1⁻¹ * γ₂.1 ∈ Gamma0 (L * b) := by
      have hmem : γ₁⁻¹ * γ₂ ∈ (Gamma0 (L * b)).subgroupOf (Gamma0 L) := by
        rw [Subgroup.mem_subgroupOf, ← gamma0ModHom_mem_borelSL2_iff hLb]
        simp only [map_mul, map_inv, h, inv_mul_cancel]
        exact Subgroup.one_mem (borelSL2 b)
      exact hmem
    have hinv_eq : γ₁.1⁻¹ = (γ₁.1⁻¹ * γ₂.1) * γ₂.1⁻¹ := by group
    rw [hinv_eq]
    change ((⇑g : ℍ → ℂ) ∣[k] mapGL ℝ ((γ₁.1⁻¹ * γ₂.1) * γ₂.1⁻¹)) z = _
    rw [map_mul, SlashAction.slash_mul]
    have hslash_inv : (⇑g : ℍ → ℂ) ∣[k] mapGL ℝ (γ₁.1⁻¹ * γ₂.1) = ⇑g :=
      SlashInvariantFormClass.slash_action_eq g (mapGL ℝ (γ₁.1⁻¹ * γ₂.1))
        (Subgroup.mem_map_of_mem _ hβ_mem)
    rw [hslash_inv]
    rfl
  have hinvB : ∀ {γ₁ γ₂ : Gamma0 L} (B : borelSL2 b),
      gamma0ModHom L b γ₁ = gamma0ModHom L b γ₂ * (B.1 : SL(2, ZMod b)) →
      ((⇑g : ℍ → ℂ) ∣[k] γ₁.1⁻¹) z = ((⇑g : ℍ → ℂ) ∣[k] γ₂.1⁻¹) z := by
    intro γ₁ γ₂ B h
    have hβ_mem : γ₁.1⁻¹ * γ₂.1 ∈ Gamma0 (L * b) := by
      have hmem : γ₁⁻¹ * γ₂ ∈ (Gamma0 (L * b)).subgroupOf (Gamma0 L) := by
        rw [Subgroup.mem_subgroupOf, ← gamma0ModHom_mem_borelSL2_iff hLb]
        simp only [map_mul, map_inv, h, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        exact inv_mem B.2
      exact hmem
    have hinv_eq : γ₁.1⁻¹ = (γ₁.1⁻¹ * γ₂.1) * γ₂.1⁻¹ := by group
    rw [hinv_eq]
    change ((⇑g : ℍ → ℂ) ∣[k] mapGL ℝ ((γ₁.1⁻¹ * γ₂.1) * γ₂.1⁻¹)) z = _
    rw [map_mul, SlashAction.slash_mul]
    have hslash_inv : (⇑g : ℍ → ℂ) ∣[k] mapGL ℝ (γ₁.1⁻¹ * γ₂.1) = ⇑g :=
      SlashInvariantFormClass.slash_action_eq g (mapGL ℝ (γ₁.1⁻¹ * γ₂.1))
        (Subgroup.mem_map_of_mem _ hβ_mem)
    rw [hslash_inv]
    rfl
  refine sum_gamma0_quotient_eq_avg_SL2ZMod hLb
    (fun A ↦ ((⇑g : ℍ → ℂ) ∣[k] (Classical.choose (gamma0ModHom_surjective hLb A⁻¹)).1⁻¹) z)
    (fun B A ↦ ?_) _ fun γ ↦ ?_
  · refine hinvB B⁻¹ ?_
    rw [Classical.choose_spec (gamma0ModHom_surjective hLb (B.1 * A)⁻¹),
      Classical.choose_spec (gamma0ModHom_surjective hLb A⁻¹), _root_.mul_inv_rev]
    rfl
  · rw [SlashInvariantForm.quotientFunc_mk]
    change ((⇑g : ℍ → ℂ) ∣[k] (mapGL ℝ γ.1)⁻¹) z = _
    rw [← map_inv]
    refine hinv ?_
    rw [Classical.choose_spec (gamma0ModHom_surjective hLb (gamma0ModHom L b γ)⁻¹⁻¹), inv_inv]

/-- A form of level `Γ₀(L)` with an expansion `Σ c(n)·e(n z/q)` has `q`-expansion coefficients
`c(m q)`. -/
theorem qExpansion_one_coeff_of_hasSum_width {L : ℕ} [NeZero L] {k : ℤ} (q : ℕ) [NeZero q]
    (T : ModularForm ((Gamma0 L).map (mapGL ℝ)) k) (c : ℕ → ℂ)
    (hc : ∀ z : ℍ, HasSum
      (fun n : ℕ ↦ c n * Function.Periodic.qParam (q : ℝ) (z : ℂ) ^ n) (T z)) (m : ℕ) :
    (qExpansion 1 T).coeff m = c (m * q) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hper1 : (1 : ℝ) ∈ Subgroup.strictPeriods ((Gamma0 L).map (mapGL ℝ)) :=
    TauCeti.one_mem_strictPeriods_Gamma0_map L
  have hperq : (q : ℝ) ∈ Subgroup.strictPeriods ((Gamma0 L).map (mapGL ℝ)) := by
    have hmem := nsmul_mem hper1 q
    simp only [nsmul_eq_mul, mul_one] at hmem
    exact hmem
  have hanaq : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (q : ℝ) ⇑T) 0 :=
    _root_.ModularFormClass.analyticAt_cuspFunction_zero T hqpos hperq
  let c' : ℕ → ℂ := fun k ↦ if q ∣ k then (qExpansion 1 T).coeff (k / q) else 0
  have hhas_qexp : ∀ z : ℍ, HasSum
      (fun k : ℕ ↦ c' k * Function.Periodic.qParam (q : ℝ) (z : ℂ) ^ k) (T z) := by
    intro z
    have h1 := ModularForm.hasSum_qExpansion (f := T) one_pos hper1 z
    have heq : (fun m' : ℕ ↦ (qExpansion 1 T).coeff m' *
        Function.Periodic.qParam 1 (z : ℂ) ^ m') =
        (fun m' : ℕ ↦ c' (q * m') *
          Function.Periodic.qParam (q : ℝ) (z : ℂ) ^ (q * m')) := by
      ext m'
      have hqp : Function.Periodic.qParam 1 (z : ℂ) ^ m' =
          Function.Periodic.qParam (q : ℝ) (z : ℂ) ^ (q * m') := by
        rw [Function.Periodic.qParam, Function.Periodic.qParam,
          ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        congr 1
        have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
        push_cast
        field_simp [hq0]
      rw [hqp]
      simp only [c', dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ (NeZero.pos q)]
    rw [heq] at h1
    have h0 : ∀ k : ℕ, k ∉ Set.range (fun m' : ℕ ↦ q * m') →
        c' k * Function.Periodic.qParam (q : ℝ) (z : ℂ) ^ k = 0 := by
      intro k hk
      have hnd : ¬ q ∣ k := by
        rintro ⟨m', rfl⟩
        exact hk ⟨m', rfl⟩
      simp [c', hnd]
    exact (Function.Injective.hasSum_iff
      (f := fun k : ℕ ↦ c' k * Function.Periodic.qParam (q : ℝ) (z : ℂ) ^ k)
      (fun a b h ↦ mul_left_cancel₀ (NeZero.ne q) h) h0).mp h1
  have huniq := TauCeti.UpperHalfPlane.qExpansion_coeff_unique hqpos hanaq hc (m * q)
  have huniq' := TauCeti.UpperHalfPlane.qExpansion_coeff_unique hqpos hanaq hhas_qexp (m * q)
  have hceq : c' (m * q) = (qExpansion 1 T).coeff m := by
    simp [c', Nat.mul_div_cancel _ (NeZero.pos q)]
  rw [← hceq, huniq', ← huniq]

/-- The conjugate `diag(N, 1)·γ·diag(N, 1)⁻¹` of `γ ∈ Γ₀(N)`. -/
def conjScale (N : ℕ) {γ : SL(2, ℤ)} (hN : (N : ℤ) ∣ γ 1 0) : SL(2, ℤ) :=
  ⟨!![γ 0 0, (N : ℤ) * γ 0 1; γ 1 0 / N, γ 1 1], by
    have hdet := γ.det_coe
    rw [Matrix.det_fin_two] at hdet ⊢
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hmul : (N : ℤ) * γ 0 1 * (γ 1 0 / N) = γ 0 1 * γ 1 0 := by
      calc (N : ℤ) * γ 0 1 * (γ 1 0 / N) = γ 0 1 * ((N : ℤ) * (γ 1 0 / N)) := by ring
        _ = γ 0 1 * γ 1 0 := by rw [Int.mul_ediv_cancel' hN]
    rw [hmul]; exact hdet⟩

theorem thetaKProd_slash_eq_conjScale (N : ℕ) [NeZero N] {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) {γ : SL(2, ℤ)} (hN : (N : ℤ) ∣ γ 1 0) (z : ℍ) :
    ((⇑(thetaKProd N hD_fund) : ℍ → ℂ) ∣[(2 : ℤ)] γ) z =
      ((⇑(thetaK hD_fund) : ℍ → ℂ) ∣[(1 : ℤ)] γ) z *
        ((⇑(thetaK hD_fund) : ℍ → ℂ) ∣[(1 : ℤ)] conjScale N hN) (TauCeti.scaleGL N • z) := by
  refine (thetaKProd_slash_eq N hD_fund hN z).trans ?_
  refine congrArg (fun δ : SL(2, ℤ) ↦ ((⇑(thetaK hD_fund) : ℍ → ℂ) ∣[(1 : ℤ)] γ) z *
    ((⇑(thetaK hD_fund) : ℍ → ℂ) ∣[(1 : ℤ)] δ) (TauCeti.scaleGL N • z)) ?_
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem conjScale_inv_apply_one_zero (N : ℕ) {γ : SL(2, ℤ)} (hN : (N : ℤ) ∣ γ 1 0) :
    (conjScale N hN)⁻¹ 1 0 = -(γ 1 0 / N) := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  rfl

theorem conjScale_inv_apply_one_one (N : ℕ) {γ : SL(2, ℤ)} (hN : (N : ℤ) ∣ γ 1 0) :
    (conjScale N hN)⁻¹ 1 1 = γ 0 0 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  rfl

theorem map_conjScale_inv {N : ℕ} [NeZero N] {q : ℕ} [NeZero q] (hNq : Nat.Coprime N q)
    {γ : SL(2, ℤ)} (hN : (N : ℤ) ∣ γ 1 0) :
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod q)) (conjScale N hN)⁻¹ =
      conjN N hNq (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod q)) γ⁻¹) := by
  ext i j
  have h10 : ((γ 1 0 / (N : ℤ) : ℤ) : ZMod q) = (N : ZMod q)⁻¹ * (γ 1 0 : ZMod q) := by
    have hmul : (N : ZMod q) * ((γ 1 0 / (N : ℤ) : ℤ) : ZMod q) = (γ 1 0 : ZMod q) := by
      have : ((N : ℤ) * (γ 1 0 / (N : ℤ)) : ℤ) = γ 1 0 := Int.mul_ediv_cancel' hN
      have := congr_arg (Int.castRingHom (ZMod q)) this
      simpa using this
    have hu : (N : ZMod q)⁻¹ * (N : ZMod q) = 1 :=
      ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime N q).mpr hNq)
    calc ((γ 1 0 / (N : ℤ) : ℤ) : ZMod q)
        = ((N : ZMod q)⁻¹ * (N : ZMod q)) * ((γ 1 0 / (N : ℤ) : ℤ) : ZMod q) := by
          rw [hu, one_mul]
      _ = (N : ZMod q)⁻¹ * ((N : ZMod q) * ((γ 1 0 / (N : ℤ) : ℤ) : ZMod q)) := by ring
      _ = (N : ZMod q)⁻¹ * (γ 1 0 : ZMod q) := by rw [hmul]
  have hentry (M : SL(2, ℤ)) (i j : Fin 2) :
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod q)) M i j = ((M i j : ℤ) : ZMod q) := rfl
  have hinv (M : SL(2, ℤ)) : M⁻¹ 0 0 = M 1 1 ∧ M⁻¹ 0 1 = -M 0 1 ∧ M⁻¹ 1 0 = -M 1 0 ∧
      M⁻¹ 1 1 = M 0 0 := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨a00, a01, a10, a11⟩ := hinv γ
  obtain ⟨b00, b01, b10, b11⟩ := hinv (conjScale N hN)
  rw [hentry]
  simp only [conjN, Matrix.of_apply, hentry, a00, a01, a10, a11]
  fin_cases i <;> fin_cases j
  · change (((conjScale N hN)⁻¹ 0 0 : ℤ) : ZMod q) = _
    rw [b00]; simp [conjScale]
  · change (((conjScale N hN)⁻¹ 0 1 : ℤ) : ZMod q) = _
    rw [b01]; simp [conjScale]
  · change (((conjScale N hN)⁻¹ 1 0 : ℤ) : ZMod q) = _
    rw [b10]; simp [conjScale, h10]
  · change (((conjScale N hN)⁻¹ 1 1 : ℤ) : ZMod q) = _
    rw [b11]; simp [conjScale]

theorem qParam_scaleGL_eq_pow {N : ℕ} [NeZero N] {h : ℝ} (z : ℍ) :
    Function.Periodic.qParam h ((TauCeti.scaleGL N • z : ℍ) : ℂ) =
      Function.Periodic.qParam h (z : ℂ) ^ N := by
  rw [TauCeti.coe_scaleGL_smul, Function.Periodic.qParam, Function.Periodic.qParam,
    ← Complex.exp_nat_mul]
  congr 1
  ring

theorem card_filter_apply_one_zero_eq (q : ℕ) [NeZero q] :
    (Finset.univ.filter (fun A : SL(2, ZMod q) ↦ A 1 0 = 0)).card = q * Nat.totient q := by
  classical
  let _ := Fintype.ofFinite (borelSL2 q)
  rw [← card_borelSL2 q, Nat.card_eq_fintype_card]
  refine Finset.card_bij (fun A hA ↦ ⟨A, (mem_borelSL2_iff A).mpr (Finset.mem_filter.mp hA).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun B _ ↦ ⟨B.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_borelSL2_iff B.1).mp B.2⟩,
      rfl⟩)

/-- Divisors `r` of `n` divisible by `a` are `a r'` with `r' ∣ n/a`. -/
theorem sum_divisors_ite_dvd {a n : ℕ} (ha : 0 < a) (hn : n ≠ 0) (F : ℕ → ℕ → ℂ) :
    ∑ r ∈ n.divisors, (if a ∣ r then F r (n / r) else 0) =
      if a ∣ n then ∑ r ∈ (n / a).divisors, F (a * r) (n / a / r) else 0 := by
  split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd
    have hm : m ≠ 0 := fun h ↦ hn (by rw [h, mul_zero])
    rw [Nat.mul_div_cancel_left _ ha, ← Finset.sum_filter]
    refine Finset.sum_nbij' (fun r ↦ r / a) (fun r' ↦ a * r') ?_ ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨hr1, ⟨r', rfl⟩⟩ := Finset.mem_filter.mp hr
      rw [Nat.mul_div_cancel_left _ ha, Nat.mem_divisors]
      exact ⟨(Nat.mul_dvd_mul_iff_left ha).mp (Nat.dvd_of_mem_divisors hr1), hm⟩
    · intro r' hr'
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨Nat.mul_dvd_mul_left a (Nat.dvd_of_mem_divisors hr'), hn⟩, dvd_mul_right _ _⟩
    · intro r hr
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hr).2
    · intro r' _
      exact Nat.mul_div_cancel_left _ ha
    · intro r hr
      obtain ⟨-, ⟨r', rfl⟩⟩ := Finset.mem_filter.mp hr
      rw [Nat.mul_div_cancel_left _ ha, Nat.mul_div_mul_left _ _ ha]
  · refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [ite_eq_right]
    exact fun h ↦ hdvd (h.trans (Nat.dvd_of_mem_divisors hr))

/-- The Gauss sum of a product of characters of coprime moduli. -/
theorem gaussSum_eq_mul_of_coprime {q a b : ℕ} [NeZero q] [NeZero a] [NeZero b] (hq : q = a * b)
    (hcop : Nat.Coprime a b) {χ : DirichletCharacter ℂ q} {χ₁ : DirichletCharacter ℂ a}
    {χ₂ : DirichletCharacter ℂ b}
    (hχ : ∀ x : ℤ, χ (x : ZMod q) = χ₁ (x : ZMod a) * χ₂ (x : ZMod b))
    (hprim : χ.IsPrimitive) (hinv : χ⁻¹ = χ)
    (hprim₁ : χ₁.IsPrimitive) (hinv₁ : χ₁⁻¹ = χ₁)
    (hprim₂ : χ₂.IsPrimitive) (hinv₂ : χ₂⁻¹ = χ₂) :
    gaussSum χ ZMod.stdAddChar =
      χ₁ (((b : ZMod a)⁻¹.val : ℕ)) * gaussSum χ₁ ZMod.stdAddChar *
        (χ₂ (((a : ZMod b)⁻¹.val : ℕ)) * gaussSum χ₂ ZMod.stdAddChar) := by
  have h := localF_map_of_dvd hq hcop hχ hprim₁ hinv₁ (1 : SL(2, ℤ)) (by simp) 0 1
  have h1 : localF q χ 1 0 1 = gaussSum χ ZMod.stdAddChar := by
    rw [localF_of_apply_one_zero hprim hinv (A := 1) (by simp) 0 1]
    simp
  have h2 : ∀ k : ℕ, localF b χ₂ 1 0 k = χ₂ k * gaussSum χ₂ ZMod.stdAddChar := by
    intro k
    rw [localF_of_apply_one_zero hprim₂ hinv₂ (A := 1) (by simp) 0 k]
    simp
  simp only [map_one] at h
  rw [h1, h2] at h
  simpa [mul_assoc] using h

end Tools

/-! ## The coefficients of `Θ_K ∣ γ` for `γ` upper triangular modulo `|D₂|` -/

section OddCoeff

variable {D D₂ Do : ℤ} [NeZero D.natAbs] [NeZero D₂.natAbs] [NeZero Do.natAbs]

/-- The splitting `D = D₂·D_o` of a negative fundamental discriminant into coprime fundamental
discriminants with `|D₂| > 1`: `|D| = |D₂|·|D_o|` and `χ_D = χ_{D₂}·χ_{D_o}`. -/
structure OddSplit (hD : Int.IsFundamentalDiscr D) (hD₂ : Int.IsFundamentalDiscr D₂)
    (hDo : Int.IsFundamentalDiscr Do) : Prop where
  neg : D < 0
  natAbs_eq : D.natAbs = D₂.natAbs * Do.natAbs
  coprime : Nat.Coprime D₂.natAbs Do.natAbs
  one_lt : 1 < D₂.natAbs
  chi_eq : ∀ x : ℤ, chiD hD (x : ZMod D.natAbs) =
    chiD hD₂ (x : ZMod D₂.natAbs) * chiD hDo (x : ZMod Do.natAbs)

/-- The coefficients of `Θ_K(|D| z)` in `e(z/|D|)`. -/
noncomputable def thetaHat (hD : Int.IsFundamentalDiscr D) (n : ℕ) : ℂ :=
  if n = 0 then thetaKConstTerm hD else if D.natAbs ∣ n then rK hD (n / D.natAbs) else 0

/-- The part of the `n`-th coefficient of `Θ_K ∣ γ` that depends only on
`A = γ⁻¹ mod |D_o|`, for `γ` upper triangular modulo `|D₂|`. -/
noncomputable def oddCoeff (hD : Int.IsFundamentalDiscr D) (hD₂ : Int.IsFundamentalDiscr D₂)
    (hDo : Int.IsFundamentalDiscr Do) (A : SL(2, ZMod Do.natAbs)) (n : ℕ) : ℂ :=
  if n = 0 then (if A 1 0 = 0 then chiD hDo (A 1 1) else 0) * thetaKConstTerm hD
  else if D₂.natAbs ∣ n then
    (gaussSum (chiD hD) ZMod.stdAddChar)⁻¹ * gaussSum (chiD hD₂) ZMod.stdAddChar *
      ∑ r ∈ (n / D₂.natAbs).divisors,
        chiD hD₂ ((((Do.natAbs : ZMod D₂.natAbs)⁻¹.val * (n / D₂.natAbs / r) : ℕ)) :
            ZMod D₂.natAbs) *
          localF Do.natAbs (chiD hDo) A (D₂.natAbs * r)
            ((D₂.natAbs : ZMod Do.natAbs)⁻¹.val * (n / D₂.natAbs / r))
  else 0

theorem chiD_isPrimitive {E : ℤ} [NeZero E.natAbs] (hE : Int.IsFundamentalDiscr E) :
    (chiD hE).IsPrimitive :=
  TauCeti.Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast hE

theorem chiD_isQuadratic {E : ℤ} [NeZero E.natAbs] (hE : Int.IsFundamentalDiscr E) :
    (chiD hE).IsQuadratic :=
  TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_isQuadratic hE

/-- `χ(c̄)² = 1` for the inverse `c̄` of `c` modulo `q`, `gcd(c, q) = 1`. -/
theorem chiD_inv_val_mul_self {E : ℤ} [NeZero E.natAbs] (hE : Int.IsFundamentalDiscr E) {c : ℕ}
    (hc : Nat.Coprime c E.natAbs) :
    chiD hE ((((c : ZMod E.natAbs)⁻¹.val : ℕ)) : ZMod E.natAbs) *
      chiD hE ((((c : ZMod E.natAbs)⁻¹.val : ℕ)) : ZMod E.natAbs) = 1 := by
  rw [ZMod.natCast_zmod_val]
  have h := TauTrack.S75.TwistFricke.apply_mul_self_of_isQuadratic (chiD_isQuadratic hE)
    (ZMod.unitOfCoprime c hc)⁻¹
  rwa [← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime] at h

variable {hD : Int.IsFundamentalDiscr D} {hD₂ : Int.IsFundamentalDiscr D₂}
  {hDo : Int.IsFundamentalDiscr Do}

omit [NeZero D₂.natAbs] [NeZero Do.natAbs] in
theorem OddSplit.gaussSum_ne_zero (h : OddSplit hD hD₂ hDo) :
    gaussSum (chiD hD) ZMod.stdAddChar ≠ 0 := by
  rw [TauTrack.ShimuraKohnen.gaussSum_chiD hD h.neg]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
    (Nat.cast_pos.mpr (NeZero.pos D.natAbs)))) Complex.I_ne_zero

theorem OddSplit.gaussSum_eq (h : OddSplit hD hD₂ hDo) :
    gaussSum (chiD hD) ZMod.stdAddChar =
      chiD hD₂ ((((Do.natAbs : ZMod D₂.natAbs)⁻¹.val : ℕ)) : ZMod D₂.natAbs) *
          gaussSum (chiD hD₂) ZMod.stdAddChar *
        (chiD hDo ((((D₂.natAbs : ZMod Do.natAbs)⁻¹.val : ℕ)) : ZMod Do.natAbs) *
          gaussSum (chiD hDo) ZMod.stdAddChar) :=
  gaussSum_eq_mul_of_coprime h.natAbs_eq h.coprime h.chi_eq (chiD_isPrimitive hD)
    (chiD_inv_eq_self hD) (chiD_isPrimitive hD₂) (chiD_inv_eq_self hD₂) (chiD_isPrimitive hDo)
    (chiD_inv_eq_self hDo)

theorem OddSplit.gaussSum_sq (h : OddSplit hD hD₂ hDo) :
    gaussSum (chiD hD) ZMod.stdAddChar ^ 2 =
      gaussSum (chiD hD₂) ZMod.stdAddChar ^ 2 * gaussSum (chiD hDo) ZMod.stdAddChar ^ 2 := by
  rw [h.gaussSum_eq]
  have hβ := chiD_inv_val_mul_self hD₂ h.coprime.symm
  have hα := chiD_inv_val_mul_self hDo h.coprime
  linear_combination
    (gaussSum (chiD hD₂) ZMod.stdAddChar ^ 2 * gaussSum (chiD hDo) ZMod.stdAddChar ^ 2 *
      chiD hDo ((((D₂.natAbs : ZMod Do.natAbs)⁻¹.val : ℕ)) : ZMod Do.natAbs) ^ 2) * hβ +
    (gaussSum (chiD hD₂) ZMod.stdAddChar ^ 2 * gaussSum (chiD hDo) ZMod.stdAddChar ^ 2) * hα

theorem OddSplit.gaussSum_odd_ne_zero (h : OddSplit hD hD₂ hDo) :
    gaussSum (chiD hDo) ZMod.stdAddChar ≠ 0 := by
  intro h0
  have := h.gaussSum_sq
  rw [h0] at this
  exact h.gaussSum_ne_zero (pow_eq_zero_iff (two_ne_zero) |>.mp (by rw [this]; ring))

/-- **The coefficients of `Θ_K ∣ γ` for `γ` upper triangular modulo `|D₂|`**: the coefficient
attached to the reduction of `M = γ⁻¹` modulo `|D|` is `χ_{D₂}(M₁₁)` times a function of the
reduction of `M` modulo `|D_o|`. -/
theorem thetaKCoeff_map_eq_oddCoeff (h : OddSplit hD hD₂ hDo) (M : SL(2, ℤ))
    (hM : (D₂.natAbs : ℤ) ∣ M 1 0) (n : ℕ) :
    thetaKCoeff hD (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod D.natAbs)) M) n =
      chiD hD₂ ((M 1 1 : ℤ) : ZMod D₂.natAbs) *
        oddCoeff hD hD₂ hDo
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod Do.natAbs)) M) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [thetaKCoeff, oddCoeff, ↓reduceIte, thetaKConstCoeff]
    have e10 : (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod D.natAbs)) M) 1 0 =
        ((M 1 0 : ℤ) : ZMod D.natAbs) := by
      rw [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    have e11 : (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod D.natAbs)) M) 1 1 =
        ((M 1 1 : ℤ) : ZMod D.natAbs) := by
      rw [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    have f10 : (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod Do.natAbs)) M) 1 0 =
        ((M 1 0 : ℤ) : ZMod Do.natAbs) := by
      rw [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    have f11 : (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod Do.natAbs)) M) 1 1 =
        ((M 1 1 : ℤ) : ZMod Do.natAbs) := by
      rw [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    rw [e10, e11, f10, f11, h.chi_eq (M 1 0), h.chi_eq (M 1 1)]
    have hz : ((M 1 0 : ℤ) : ZMod D₂.natAbs) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hM
    have : Fact (1 < D₂.natAbs) := ⟨h.one_lt⟩
    rw [hz, MulChar.map_zero, zero_mul, zero_mul, add_zero]
    have hiff : ((M 1 0 : ℤ) : ZMod D.natAbs) = 0 ↔ ((M 1 0 : ℤ) : ZMod Do.natAbs) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd, h.natAbs_eq,
        Nat.cast_mul]
      exact ⟨fun hd ↦ (dvd_mul_left _ _).trans hd,
        fun hd ↦ (Nat.isCoprime_iff_coprime.mpr h.coprime).mul_dvd hM hd⟩
    by_cases h0 : ((M 1 0 : ℤ) : ZMod Do.natAbs) = 0
    · rw [if_pos (hiff.mpr h0), if_pos h0]
      ring
    · rw [if_neg (mt hiff.mp h0), if_neg h0]
      ring
  · simp only [thetaKCoeff, oddCoeff, hn, ↓reduceIte]
    simp only [localF_map_of_dvd h.natAbs_eq h.coprime h.chi_eq (chiD_isPrimitive hD₂)
      (chiD_inv_eq_self hD₂) M hM]
    rw [sum_divisors_ite_dvd (NeZero.pos _) hn (fun r k ↦
      chiD hD₂ ((M 1 1 : ℤ) : ZMod D₂.natAbs) *
        chiD hD₂ ((((Do.natAbs : ZMod D₂.natAbs)⁻¹.val * k : ℕ)) : ZMod D₂.natAbs) *
        gaussSum (chiD hD₂) ZMod.stdAddChar *
        localF Do.natAbs (chiD hDo)
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod Do.natAbs)) M) r
          ((D₂.natAbs : ZMod Do.natAbs)⁻¹.val * k))]
    split_ifs with hdvd
    · simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    · rw [mul_zero, mul_zero]

/-- At an upper triangular matrix `oddCoeff` is `χ_{D_o}(d)` times the coefficients of
`Θ_K(|D| z)`. -/
theorem oddCoeff_of_apply_one_zero (h : OddSplit hD hD₂ hDo) {A : SL(2, ZMod Do.natAbs)}
    (hA : A 1 0 = 0) (n : ℕ) :
    oddCoeff hD hD₂ hDo A n = chiD hDo (A 1 1) * thetaHat hD n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [oddCoeff, thetaHat, hA]
  · simp only [oddCoeff, thetaHat, hn, ↓reduceIte]
    by_cases ha : D₂.natAbs ∣ n
    · rw [if_pos ha]
      have hna : n / D₂.natAbs ≠ 0 := by
        obtain ⟨t, rfl⟩ := ha
        rw [Nat.mul_div_cancel_left _ (NeZero.pos _)]
        exact fun h0 ↦ hn (by rw [h0, mul_zero])
      have hbr : ∀ r : ℕ, Do.natAbs ∣ D₂.natAbs * r ↔ Do.natAbs ∣ r :=
        fun r ↦ h.coprime.symm.dvd_mul_left
      have hk : ∀ k : ℕ,
          chiD hD₂ ((((Do.natAbs : ZMod D₂.natAbs)⁻¹.val * k : ℕ)) : ZMod D₂.natAbs) *
            chiD hDo ((((D₂.natAbs : ZMod Do.natAbs)⁻¹.val * k : ℕ)) : ZMod Do.natAbs) =
          chiD hD₂ ((((Do.natAbs : ZMod D₂.natAbs)⁻¹.val : ℕ)) : ZMod D₂.natAbs) *
            chiD hDo ((((D₂.natAbs : ZMod Do.natAbs)⁻¹.val : ℕ)) : ZMod Do.natAbs) *
            chiD hD (k : ZMod D.natAbs) := by
        intro k
        have := h.chi_eq (k : ℤ)
        simp only [Int.cast_natCast] at this
        rw [this]
        push_cast
        rw [map_mul, map_mul]
        ring
      have hterm : ∀ r : ℕ,
          chiD hD₂ ((((Do.natAbs : ZMod D₂.natAbs)⁻¹.val * (n / D₂.natAbs / r) : ℕ)) :
              ZMod D₂.natAbs) *
            localF Do.natAbs (chiD hDo) A (D₂.natAbs * r)
              ((D₂.natAbs : ZMod Do.natAbs)⁻¹.val * (n / D₂.natAbs / r)) =
          if Do.natAbs ∣ r then
            chiD hDo (A 1 1) * (chiD hD₂ ((((Do.natAbs : ZMod D₂.natAbs)⁻¹.val : ℕ)) :
                ZMod D₂.natAbs) *
              chiD hDo ((((D₂.natAbs : ZMod Do.natAbs)⁻¹.val : ℕ)) : ZMod Do.natAbs) *
              gaussSum (chiD hDo) ZMod.stdAddChar) *
              chiD hD ((n / D₂.natAbs / r : ℕ) : ZMod D.natAbs)
          else 0 := by
        intro r
        rw [localF_of_apply_one_zero (chiD_isPrimitive hDo) (chiD_inv_eq_self hDo) hA]
        simp only [hbr]
        split_ifs
        · linear_combination (chiD hDo (A 1 1) * gaussSum (chiD hDo) ZMod.stdAddChar) *
            hk (n / D₂.natAbs / r)
        · rw [mul_zero]
      rw [Finset.sum_congr rfl fun r _ ↦ hterm r,
        sum_divisors_ite_dvd (NeZero.pos Do.natAbs) hna (fun _ k ↦
          chiD hDo (A 1 1) * (chiD hD₂ ((((Do.natAbs : ZMod D₂.natAbs)⁻¹.val : ℕ)) :
                ZMod D₂.natAbs) *
              chiD hDo ((((D₂.natAbs : ZMod Do.natAbs)⁻¹.val : ℕ)) : ZMod Do.natAbs) *
              gaussSum (chiD hDo) ZMod.stdAddChar) *
            chiD hD (k : ZMod D.natAbs))]
      simp only [Nat.dvd_div_iff_mul_dvd ha, Nat.div_div_eq_div_mul, ← h.natAbs_eq]
      split_ifs with hd
      · have hdd : ∀ i : ℕ, n / (D.natAbs * i) = n / D.natAbs / i :=
          fun i ↦ (Nat.div_div_eq_div_mul _ _ _).symm
        simp only [hdd, ← Finset.mul_sum]
        rw [Nat.sum_div_divisors (n / D.natAbs) (fun d ↦ chiD hD (d : ZMod D.natAbs))]
        have hG := h.gaussSum_ne_zero
        have hrel := h.gaussSum_eq
        rw [rK]
        field_simp
        rw [hrel]
        ring
      · rw [mul_zero, mul_zero]
    · rw [if_neg ha, if_neg fun hd ↦ ha ((Dvd.intro _ h.natAbs_eq.symm).trans hd), mul_zero]

/-- The average over `SL₂(ℤ/|D_o|)` of the products of two coefficients. -/
noncomputable def oddAvg (hD : Int.IsFundamentalDiscr D) (hD₂ : Int.IsFundamentalDiscr D₂)
    (hDo : Int.IsFundamentalDiscr Do) (e : ℕ) (he : Nat.Coprime e Do.natAbs) (n₁ n₂ : ℕ) : ℂ :=
  ((Do.natAbs : ℂ) * (Nat.totient Do.natAbs : ℂ))⁻¹ *
    ∑ A : SL(2, ZMod Do.natAbs),
      oddCoeff hD hD₂ hDo A n₁ * oddCoeff hD hD₂ hDo (conjN e he A) n₂

/-- **The boundary terms**: when one of the two indices is `0` only the upper triangular
matrices contribute. -/
theorem oddAvg_of_eq_zero (h : OddSplit hD hD₂ hDo) (e : ℕ) (he : Nat.Coprime e Do.natAbs)
    {n₁ n₂ : ℕ} (h0 : n₁ = 0 ∨ n₂ = 0) :
    oddAvg hD hD₂ hDo e he n₁ n₂ = thetaHat hD n₁ * thetaHat hD n₂ := by
  have key : ∀ A : SL(2, ZMod Do.natAbs),
      oddCoeff hD hD₂ hDo A n₁ * oddCoeff hD hD₂ hDo (conjN e he A) n₂ =
        if A 1 0 = 0 then thetaHat hD n₁ * thetaHat hD n₂ else 0 := by
    intro A
    by_cases hA : A 1 0 = 0
    · have hA' : (conjN e he A) 1 0 = 0 := by rw [conjN_apply_10, hA, mul_zero]
      rw [if_pos hA, oddCoeff_of_apply_one_zero h hA, oddCoeff_of_apply_one_zero h hA',
        conjN_apply_11]
      have hu : IsUnit (A 1 1) := by
        have hdet := A.det_coe
        rw [Matrix.det_fin_two, hA, mul_zero, sub_zero] at hdet
        exact isUnit_iff_exists_inv'.mpr ⟨A 0 0, hdet⟩
      obtain ⟨u, hu⟩ := hu
      have hsq := TauTrack.S75.TwistFricke.apply_mul_self_of_isQuadratic (chiD_isQuadratic hDo) u
      rw [hu] at hsq
      linear_combination (thetaHat hD n₁ * thetaHat hD n₂) * hsq
    · rw [if_neg hA]
      rcases h0 with rfl | rfl
      · have h0 : oddCoeff hD hD₂ hDo A 0 = 0 := by
          rw [oddCoeff, if_pos rfl, if_neg hA, zero_mul]
        rw [h0, zero_mul]
      · have hA' : (conjN e he A) 1 0 ≠ 0 := by
          rw [conjN_apply_10]
          intro hc
          apply hA
          have h1 := congrArg (fun x ↦ (e : ZMod Do.natAbs) * x) hc
          simp only [mul_zero, ← mul_assoc, natCast_mul_inv_zmod_of_coprime he, one_mul] at h1
          exact h1
        have h0 : oddCoeff hD hD₂ hDo (conjN e he A) 0 = 0 := by
          rw [oddCoeff, if_pos rfl, if_neg hA', zero_mul]
        rw [h0, mul_zero]
  rw [oddAvg]
  simp only [key]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    card_filter_apply_one_zero_eq, nsmul_eq_mul]
  have hb : (Do.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hφ : (Nat.totient Do.natAbs : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos _)).ne'
  push_cast
  field_simp

/-- **The interior terms** as sums of the local trace sums at `|D_o|`. -/
theorem oddAvg_of_ne_zero (h : OddSplit hD hD₂ hDo) (e : ℕ) (he : Nat.Coprime e Do.natAbs)
    {n₁ n₂ : ℕ} (h₁ : n₁ ≠ 0) (h₂ : n₂ ≠ 0) :
    oddAvg hD hD₂ hDo e he n₁ n₂ =
      if D₂.natAbs ∣ n₁ ∧ D₂.natAbs ∣ n₂ then
        ∑ r₁ ∈ (n₁ / D₂.natAbs).divisors, ∑ r₂ ∈ (n₂ / D₂.natAbs).divisors,
          chiD hD₂ ((n₁ / D₂.natAbs / r₁ : ℕ) : ZMod D₂.natAbs) *
            chiD hD₂ ((n₂ / D₂.natAbs / r₂ : ℕ) : ZMod D₂.natAbs) *
            localTraceSum Do.natAbs (chiD hDo) e he (D₂.natAbs * r₁) (n₁ / D₂.natAbs / r₁)
              (D₂.natAbs * r₂) (n₂ / D₂.natAbs / r₂)
      else 0 := by
  split_ifs with hd
  · obtain ⟨hd₁, hd₂⟩ := hd
    simp only [oddAvg, oddCoeff, h₁, h₂, ↓reduceIte, hd₁, hd₂]
    set g : ℂ := (gaussSum (chiD hD) ZMod.stdAddChar)⁻¹ * gaussSum (chiD hD₂) ZMod.stdAddChar
      with hg
    set Go : ℂ := gaussSum (chiD hDo) ZMod.stdAddChar with hGo
    set β : ℂ := chiD hD₂ ((((Do.natAbs : ZMod D₂.natAbs)⁻¹.val : ℕ)) : ZMod D₂.natAbs) with hβ
    have hββ : β * β = 1 := chiD_inv_val_mul_self hD₂ h.coprime.symm
    have hGo0 : Go ≠ 0 := h.gaussSum_odd_ne_zero
    have hgg : g * g * Go ^ 2 = 1 := by
      have hG := h.gaussSum_ne_zero
      have hsq := h.gaussSum_sq
      calc g * g * Go ^ 2
          = ((gaussSum (chiD hD) ZMod.stdAddChar)⁻¹) ^ 2 *
              (gaussSum (chiD hD₂) ZMod.stdAddChar ^ 2 * Go ^ 2) := by rw [hg]; ring
        _ = ((gaussSum (chiD hD) ZMod.stdAddChar)⁻¹) ^ 2 *
              gaussSum (chiD hD) ZMod.stdAddChar ^ 2 := by rw [hsq]
        _ = 1 := by field_simp
    have hF : ∀ A : SL(2, ZMod Do.natAbs),
        (g * ∑ r ∈ (n₁ / D₂.natAbs).divisors,
          chiD hD₂ ((((Do.natAbs : ZMod D₂.natAbs)⁻¹.val * (n₁ / D₂.natAbs / r) : ℕ)) :
              ZMod D₂.natAbs) *
            localF Do.natAbs (chiD hDo) A (D₂.natAbs * r)
              ((D₂.natAbs : ZMod Do.natAbs)⁻¹.val * (n₁ / D₂.natAbs / r))) *
        (g * ∑ r ∈ (n₂ / D₂.natAbs).divisors,
          chiD hD₂ ((((Do.natAbs : ZMod D₂.natAbs)⁻¹.val * (n₂ / D₂.natAbs / r) : ℕ)) :
              ZMod D₂.natAbs) *
            localF Do.natAbs (chiD hDo) (conjN e he A) (D₂.natAbs * r)
              ((D₂.natAbs : ZMod Do.natAbs)⁻¹.val * (n₂ / D₂.natAbs / r))) =
        ∑ r₁ ∈ (n₁ / D₂.natAbs).divisors, ∑ r₂ ∈ (n₂ / D₂.natAbs).divisors,
          (g * g * (β * β) * (chiD hD₂ ((n₁ / D₂.natAbs / r₁ : ℕ) : ZMod D₂.natAbs) *
            chiD hD₂ ((n₂ / D₂.natAbs / r₂ : ℕ) : ZMod D₂.natAbs))) *
          (localF Do.natAbs (chiD hDo) A (D₂.natAbs * r₁)
              ((D₂.natAbs : ZMod Do.natAbs)⁻¹.val * (n₁ / D₂.natAbs / r₁)) *
            localF Do.natAbs (chiD hDo) (conjN e he A) (D₂.natAbs * r₂)
              ((D₂.natAbs : ZMod Do.natAbs)⁻¹.val * (n₂ / D₂.natAbs / r₂))) := by
      intro A
      rw [mul_mul_mul_comm, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
      push_cast
      rw [map_mul, map_mul]
      ring
    rw [Finset.sum_congr rfl fun A _ ↦ hF A, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [← Finset.mul_sum]
    have hu : (((ZMod.unitOfCoprime D₂.natAbs h.coprime)⁻¹ : (ZMod Do.natAbs)ˣ) :
        ZMod Do.natAbs) = (D₂.natAbs : ZMod Do.natAbs)⁻¹ := by
      rw [← ZMod.inv_coe_unit, ZMod.coe_unitOfCoprime]
    have hsc := localTraceSum_scale_k Do.natAbs (chiD_isQuadratic hDo) e he
      (ZMod.unitOfCoprime D₂.natAbs h.coprime)⁻¹ (D₂.natAbs * r₁) (n₁ / D₂.natAbs / r₁)
      (D₂.natAbs * r₂) (n₂ / D₂.natAbs / r₂)
    rw [hu] at hsc
    rw [← hsc, localTraceSum, mul_inv]
    have hgg' : g * g = (Go ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left hgg
    rw [hββ, hgg']
    ring
  · have hz : ∀ A : SL(2, ZMod Do.natAbs),
        oddCoeff hD hD₂ hDo A n₁ * oddCoeff hD hD₂ hDo (conjN e he A) n₂ = 0 := by
      intro A
      rcases not_and_or.mp hd with hd' | hd'
      · simp [oddCoeff, h₁, hd']
      · simp [oddCoeff, h₂, hd']
    rw [oddAvg, Finset.sum_eq_zero fun A _ ↦ hz A, mul_zero]

/-- **The interior terms are the genus sums of formula (F).** -/
theorem oddAvg_mul_mul_eq_genusTermTw (h : OddSplit hD hD₂ hDo) (e : ℕ)
    (he : Nat.Coprime e Do.natAbs) {m n₁ n₂ : ℕ} (h₁ : n₁ ≠ 0) (h₂ : n₂ ≠ 0)
    (hsum : n₁ + e * n₂ = m * Do.natAbs) :
    oddAvg hD hD₂ hDo e he (D₂.natAbs * n₁) (D₂.natAbs * n₂) =
      genusTermTw e hDo (fun k ↦ chiD hD₂ (k : ZMod D₂.natAbs)) n₁ n₂ := by
  have ha : D₂.natAbs ≠ 0 := NeZero.ne _
  rw [oddAvg_of_ne_zero h e he (mul_ne_zero ha h₁) (mul_ne_zero ha h₂),
    if_pos ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩, Nat.mul_div_cancel_left _ (NeZero.pos _),
    Nat.mul_div_cancel_left _ (NeZero.pos _)]
  exact sum_divisors_localTraceSum_twist e D₂.natAbs hDo he h.coprime
    (fun k ↦ chiD hD₂ (k : ZMod D₂.natAbs)) hsum

end OddCoeff

end TauTrack.GrossZagier.TunnellClasses
