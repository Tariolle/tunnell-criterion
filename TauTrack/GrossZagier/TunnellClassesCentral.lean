
import TauTrack.GrossZagier.TunnellClassesOrders
import TauTrack.GrossZagier.TunnellWaldspurger

set_option maxHeartbeats 1600000


/-!
For a fundamental discriminant `D < 0` the corpus proves, with no coprimality hypothesis between
level and discriminant (`petersson_trace_eq_central_L_product`),

`⟪f₃₂, tr_{32|D| → 32}(Θ_K · E₁^{(32, D)})⟫ = (32 / 8π²) √|D| · L(f₃₂, 1) · L(f₃₂ ⊗ χ_D, 1)`.

For `2 ∣ D` the trace has not been evaluated in Lean. This file isolates that evaluation as one
hypothesis per class and derives the central value formulas from it.

* `TraceHeightU m` (`D = −8m`):
  `tr(Θ_K · E₁) = 4 · grossThetaU (#embUType (2m) 0) (#embUType (2m) 2)`;
* `TraceHeightS n` (`D = −4n`): `tr(Θ_K · E₁) = grossThetaS N₀₀ N₀₁ N₁₀ N₁₁` with
  `N_st = #embSType n s t`.

Both are equalities of two explicit modular forms of weight `2` on `Γ₀(32)`: the left side is
the trace of a product of weight-one theta series, the right side a combination of the theta
series of the classes of the orders `S = ℤ[i] + 4𝒪_H`, `U = ℤ[i+j] + 4𝒪_H` with coefficients
built from embedding numbers by local type at `2`. Neither names an `L`-value or Tunnell's
count. They are supported by the cases `D = −4`, `D = −8` and by a floating-point evaluation of
the trace for twelve discriminants (`scripts/numerics/tunnell_classes_trace.py`); see
`docs/TUNNELL-CLASSES-1-2.md`, Section 5. They are hypotheses here, not theorems.

* `eisU_eq`, `eisS_eq`: the theta combinations of the trivial characters are the explicit
  Eisenstein series `−E⁽²⁾/48 + E⁽¹⁶⁾/48 − E⁽³²⁾/24` (`correctedE2AtLevel 32`).
* `heckeTNat_three_eisSTwist`: the theta combination `eisSTwist` of the character
  `(1, −1, −1, 1)` of `Cl(S)` is a `T₃`-eigenform with eigenvalue `−4`.
* `peterssonInnerCosetsMF_eta32_eisU`, `…_eisS`, `…_eisSTwist`: `f₃₂` is orthogonal to the
  three.
* `tunnell_waldspurger_even_of_traceHeight`: for `m ≡ 1 (mod 4)`, `TraceHeightU m` implies
  `√(2m) · L(f₃₂, 1) · L(f₃₂ ⊗ χ_{−8m}, 1) = π² · ⟪f₃₂, f₃₂⟫ · b(m)²`,
  `b(m) = coeff_m (tunnellSeries 2)`.
* `tunnell_waldspurger_mod8_eq_1_of_traceHeight`: for `n ≡ 1 (mod 8)`, `TraceHeightS n`
  implies
  `√n · L(f₃₂, 1) · L(f₃₂ ⊗ χ_{−4n}, 1) = (π² / 2) · ⟪f₃₂, f₃₂⟫ · a(n)²`,
  `a(n) = coeff_n (tunnellSeries 1)`: the same constant as for `n ≡ 3 (mod 8)`
  (`tunnell_waldspurger_mod8_eq_3`).
-/

open Complex ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
  HeckeRing.GL2 TauCeti PowerSeries
open scoped MatrixGroups ArithmeticFunction.sigma ComplexConjugate

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions TauTrack.S54
  TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.GrossProjections
  TauTrack.Siegel.Tunnell TauCeti.ModularForm TauCeti.EisensteinSeries TauCeti.IntegralLattice
  TauTrack.S52
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Siegel (shellCount)

/-! ## The Eisenstein combinations of the trivial characters -/

/-- The explicit Eisenstein series `−E⁽²⁾/48 + E⁽¹⁶⁾/48 − E⁽³²⁾/24` of level `32`
(`q`-expansion `1 + q + 2q² + 4q³ + 4q⁴ + 6q⁵ + …`). -/
noncomputable def eisExplicit : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  (-1 / 48 : ℂ) • correctedE2AtLevel 32 ⟨2, by decide⟩ +
  (1 / 48 : ℂ) • correctedE2AtLevel 32 ⟨16, by decide⟩ +
  (-1 / 24 : ℂ) • correctedE2AtLevel 32 ⟨32, by decide⟩

/-- **`(θ_U + θ_{U,J})/2` is an explicit Eisenstein series.** -/
theorem eisU_eq : eisU = eisExplicit := by
  rw [← sub_eq_zero]
  apply modForm32_eq_zero_of_coeff
  intro i hi
  have hs : ∀ k < 9, (σ 1 k : ℕ) = [0, 1, 3, 4, 7, 6, 12, 8, 15].getD k 0 := by decide
  rw [map_sub, eisU, eisExplicit, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    map_add, coeff32_thetaForm, coeff32_thetaForm, shells_gramU i hi, shells_gramUJ i hi]
  simp only [coeff32_apply, qExpansion_coeff_correctedE2AtLevel, smul_eq_mul]
  interval_cases i <;> simp [shellsU, shellsUJ, hs] <;> norm_num

/-- **`(θ_S + 2θ_{S,a} + θ_{S,ab})/4` is the same Eisenstein series.** -/
theorem eisS_eq : eisS = eisExplicit := by
  rw [← sub_eq_zero]
  apply modForm32_eq_zero_of_coeff
  intro i hi
  have hs : ∀ k < 9, (σ 1 k : ℕ) = [0, 1, 3, 4, 7, 6, 12, 8, 15].getD k 0 := by decide
  rw [map_sub, eisS, eisExplicit, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    map_add, map_add, map_smul, coeff32_thetaForm, coeff32_thetaForm, coeff32_thetaForm,
    shells_gramS i hi, shells_gramSa i hi, shells_gramSab i hi]
  simp only [coeff32_apply, qExpansion_coeff_correctedE2AtLevel, smul_eq_mul]
  interval_cases i <;> simp [shellsS, shellsSa, shellsSab, hs] <;> norm_num

/-! ## Hecke eigenvalues of `f₃₂` at `3` and `5`, and orthogonality to `eisExplicit` -/

private theorem qExpansion_restrict_eta32_coeff (k : ℕ) :
    (qExpansion 1 (CuspForm.restrict (Subgroup.map_mono (Gamma1_in_Gamma0 32))
      eta32FormGamma0)).coeff k = ((eta32Series.coeff k : ℤ) : ℂ) := by
  have heq : (⇑(CuspForm.restrict (Subgroup.map_mono (Gamma1_in_Gamma0 32)) eta32FormGamma0) :
      ℍ → ℂ) = ⇑eta32FormGamma0 := rfl
  rw [← qExpansion_eta32FormGamma0_coeff k, heq]

/-- `T_p f₃₂ = a_p f₃₂` for an odd prime `p`, from the multiplicativity and the prime-power
recurrence of the coefficients of `η(4z)²η(8z)²`. -/
private theorem heckeTCuspNat_prime_eta32 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    heckeTCuspNat (N := 32) 2 p (_hn := ⟨hp.ne_zero⟩)
        (CuspForm.restrict (Subgroup.map_mono (Gamma1_in_Gamma0 32)) eta32FormGamma0) =
      ((eta32Series.coeff p : ℤ) : ℂ) •
        CuspForm.restrict (Subgroup.map_mono (Gamma1_in_Gamma0 32)) eta32FormGamma0 := by
  set F := CuspForm.restrict (Subgroup.map_mono (Gamma1_in_Gamma0 32)) eta32FormGamma0
  have hF : F ∈ cuspFormCharSpace (N := 32) 2 (1 : (ZMod 32)ˣ →* ℂˣ) :=
    restrict_mem_cuspFormCharSpace_one eta32FormGamma0
  have hp32 : Nat.Coprime p 32 := by
    rw [show (32 : ℕ) = 2 ^ 5 by norm_num]
    exact ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right 5
  rw [heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hp hp32 hF]
  intro m
  simp only [F, qExpansion_restrict_eta32_coeff, MonoidHom.one_apply, Units.val_one, one_mul,
    show ((2 : ℤ) - 1) = 1 by norm_num, zpow_one]
  by_cases hmp : p ∣ m
  · obtain ⟨k, rfl⟩ := hmp
    have hdiv : p * k / p = k := Nat.mul_div_right k hp.pos
    simp only [dvd_mul_right, hdiv, ↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0
      simp [TauTrack.S56.coeff_eta32Series_zero]
    · have hrec := TauTrack.S56.hecke32_prime_pow hp hp2
      have hord := Nat.ordProj_mul_ordCompl_eq_self k p
      set e := k.factorization p
      set r := k / p ^ e
      have hr_cop : Nat.Coprime p r :=
        hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hk0)
      have hr_pow_cop : ∀ n : ℕ, Nat.Coprime (p ^ n) r := fun n ↦ hr_cop.pow_left n
      have hk_eq : k = p ^ e * r := hord.symm
      have hpk_eq : p * k = p ^ (e + 1) * r := by rw [hk_eq]; ring
      have hppk_eq : p * (p * k) = p ^ (e + 2) * r := by rw [hk_eq]; ring
      rw [hppk_eq, hpk_eq, hk_eq,
        TauTrack.S56.hecke32_mul (hr_pow_cop (e + 2)),
        TauTrack.S56.hecke32_mul (hr_pow_cop (e + 1)),
        TauTrack.S56.hecke32_mul (hr_pow_cop e),
        hrec e]
      push_cast
      ring
  · have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hmp
    simp only [hmp, ↓reduceIte, sub_zero]
    rw [TauTrack.S56.hecke32_mul hcop]
    push_cast
    ring

private theorem eta32Series_coeff_three : eta32Series.coeff 3 = 0 :=
  coeff_eta32Series_of_mod_four (n := 3) (by decide)

private theorem eta32Series_coeff_five : eta32Series.coeff 5 = -2 := by
  have h := coeff_eta32Series_prime (p := 5) (by decide) (m₀ := 1) (k := 1)
    (by norm_num) (by norm_num)
  linarith

/-- `f₃₂` is orthogonal to the explicit Eisenstein series `eisExplicit`. -/
theorem peterssonInnerCosetsMF_eta32_eisExplicit :
    peterssonInnerCosetsMF eta32FormGamma0 eisExplicit = 0 := by
  rw [eisExplicit]
  simp only [peterssonInnerCosetsMF_add_right, peterssonInnerCosetsMF_smul_right]
  have h5 := heckeTCuspNat_prime_eta32 Nat.prime_five (by decide)
  rw [eta32Series_coeff_five, show (((-2 : ℤ)) : ℂ) = (-2 : ℂ) by norm_num] at h5
  have north (d : {d : ℕ // 1 < d ∧ d ∣ 32}) :
      peterssonInnerCosetsMF eta32FormGamma0 (correctedE2AtLevel 32 d) = 0 :=
    peterssonInnerCosetsMF_Gamma0_eq_zero_of_hecke_ne (N := 32) (n := 5) 2
      (by decide) eta32FormGamma0 (correctedE2AtLevel 32 d)
      h5
      (by simpa using heckeTNat_correctedE2AtLevel (N := 32) d Nat.prime_five (by decide))
      (by norm_num [map_ofNat])
  simp only [north, mul_zero, add_zero]

theorem peterssonInnerCosetsMF_eta32_eisU :
    peterssonInnerCosetsMF eta32FormGamma0 eisU = 0 := by
  rw [eisU_eq, peterssonInnerCosetsMF_eta32_eisExplicit]

theorem peterssonInnerCosetsMF_eta32_eisS :
    peterssonInnerCosetsMF eta32FormGamma0 eisS = 0 := by
  rw [eisS_eq, peterssonInnerCosetsMF_eta32_eisExplicit]

/-! ## Even `n = 2m`: the central value from the trace identity -/

/-- **The trace identity for `D = −8m`** (hypothesis of
`tunnell_waldspurger_even_of_traceHeight`; not proved here):
`tr_{32|D| → 32}(Θ_K · E₁^{(32, D)}) = 4 · grossThetaU N₀ N₂`, where `N₀`, `N₂` are the numbers of
embeddings of `ℤ[√−2m]` into `U` whose coordinate on `2k` is `≡ 0`, resp. `≡ 2`, modulo `4`. -/
def TraceHeightU (m : ℕ) (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ)))
    [NeZero (-(8 * m : ℤ)).natAbs] : Prop :=
  traceMF 32 (32 * (-(8 * m : ℤ)).natAbs) (dvd_mul_right 32 (-(8 * m : ℤ)).natAbs)
      (thetaKE1Prod 32 hD_fund) =
    (4 : ℂ) • grossThetaU ((embUType (2 * m) 0).ncard : ℚ) ((embUType (2 * m) 2).ncard : ℚ)

/-! ## The twisted Eisenstein combination `eisSTwist` -/

/-- The representation numbers `r(6m)`, `m < 9`, of `gramS`. -/
def shells3S : List ℕ := [1, 0, 0, 20, 16, 0, 52, 64, 32]

private theorem shellCount3_gramS : ∀ m : ℕ, m < 9 →
    shellCount gramS.G 4 4 1 1 (2 * (3 * (m : ℤ))) = shells3S.getD m 0 := by decide +kernel

theorem shells3_gramS (m : ℕ) (hm : m < 9) :
    gramS.lattice.representationNumber (2 * ((3 * m : ℕ) : ℚ)) = shells3S.getD m 0 := by
  have h := gramS.representationNumber_eq_shellCount (2 * (3 * m)) 4 4 1 1
    (by simp [gramS]; omega) (by simp [gramS]; omega) (by simp [gramS]; omega)
    (by simp [gramS]; omega)
  push_cast at h ⊢
  rw [h, shellCount3_gramS m hm]

/-- The representation numbers `r(6m)`, `m < 9`, of `gramSa`. -/
def shells3Sa : List ℕ := [1, 8, 16, 0, 16, 48, 0, 0, 32]

private theorem shellCount3_gramSa : ∀ m : ℕ, m < 9 →
    shellCount gramSa.G 3 3 3 3 (2 * (3 * (m : ℤ))) = shells3Sa.getD m 0 := by decide +kernel

theorem shells3_gramSa (m : ℕ) (hm : m < 9) :
    gramSa.lattice.representationNumber (2 * ((3 * m : ℕ) : ℚ)) = shells3Sa.getD m 0 := by
  have h := gramSa.representationNumber_eq_shellCount (2 * (3 * m)) 3 3 3 3
    (by simp [gramSa]; omega) (by simp [gramSa]; omega) (by simp [gramSa]; omega)
    (by simp [gramSa]; omega)
  push_cast at h ⊢
  rw [h, shellCount3_gramSa m hm]

/-- The representation numbers `r(6m)`, `m < 9`, of `gramSab`. -/
def shells3Sab : List ℕ := [1, 0, 0, 32, 16, 0, 52, 64, 32]

private theorem shellCount3_gramSab : ∀ m : ℕ, m < 9 →
    shellCount gramSab.G 3 3 2 2 (2 * (3 * (m : ℤ))) = shells3Sab.getD m 0 := by decide +kernel

theorem shells3_gramSab (m : ℕ) (hm : m < 9) :
    gramSab.lattice.representationNumber (2 * ((3 * m : ℕ) : ℚ)) = shells3Sab.getD m 0 := by
  have h := gramSab.representationNumber_eq_shellCount (2 * (3 * m)) 3 3 2 2
    (by simp [gramSab]; omega) (by simp [gramSab]; omega) (by simp [gramSab]; omega)
    (by simp [gramSab]; omega)
  push_cast at h ⊢
  rw [h, shellCount3_gramSab m hm]

private theorem coeff32_eisSTwist (j : ℕ) (hj : j < 9) :
    coeff32 j eisSTwist = (1 / 4 : ℂ) * ((shellsS.getD j 0 : ℂ) - 2 * (shellsSa.getD j 0 : ℂ) +
      (shellsSab.getD j 0 : ℂ)) := by
  rw [eisSTwist, map_smul, map_add, map_sub, map_smul, coeff32_thetaForm, coeff32_thetaForm,
    coeff32_thetaForm, shells_gramS j hj, shells_gramSa j hj, shells_gramSab j hj]
  simp only [smul_eq_mul]

private theorem coeff32_three_mul_eisSTwist (j : ℕ) (hj : j < 9) :
    coeff32 (3 * j) eisSTwist = (1 / 4 : ℂ) * ((shells3S.getD j 0 : ℂ) -
      2 * (shells3Sa.getD j 0 : ℂ) + (shells3Sab.getD j 0 : ℂ)) := by
  rw [eisSTwist, map_smul, map_add, map_sub, map_smul, coeff32_thetaForm, coeff32_thetaForm,
    coeff32_thetaForm, shells3_gramS j hj, shells3_gramSa j hj, shells3_gramSab j hj]
  simp only [smul_eq_mul]

/-- **`eisSTwist` is a `T₃`-eigenform with eigenvalue `−4 = χ₋₄(3)σ(3)`.** The form
`T₃ eisSTwist + 4 eisSTwist` has trivial nebentypus, hence lies in `M₂(Γ₀(32))`, and its first
nine coefficients vanish. -/
theorem heckeTNat_three_eisSTwist :
    heckeTNat (N := 32) 2 3 (_hn := ⟨Nat.prime_three.ne_zero⟩)
        (ModularForm.restrict (Subgroup.map_mono (Gamma1_in_Gamma0 32)) eisSTwist) =
      (-4 : ℂ) • ModularForm.restrict (Subgroup.map_mono (Gamma1_in_Gamma0 32)) eisSTwist := by
  have : NeZero 3 := ⟨Nat.prime_three.ne_zero⟩
  set G := ModularForm.restrict (Subgroup.map_mono (Gamma1_in_Gamma0 32)) eisSTwist with hGdef
  have hG : G ∈ modFormCharSpace (N := 32) 2 (1 : (ZMod 32)ˣ →* ℂˣ) :=
    restrict_mem_modFormCharSpace_one eisSTwist
  have hTG : heckeTNat 2 3 G ∈ modFormCharSpace (N := 32) 2 (1 : (ZMod 32)ˣ →* ℂˣ) :=
    heckeTNat_mem_modFormCharSpace 2 (1 : (ZMod 32)ˣ →* ℂˣ) Nat.prime_three hG
  have hcoeffG : ∀ k, (qExpansion 1 G).coeff k = coeff32 k eisSTwist := fun k ↦ rfl
  have hrec : ∀ m : ℕ, (qExpansion 1 (heckeTNat 2 3 G)).coeff m =
      (qExpansion 1 G).coeff (3 * m) +
        if 3 ∣ m then 3 * (qExpansion 1 G).coeff (m / 3) else 0 := by
    intro m
    rw [heckeTNat_def]
    have h :=
      qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace
      2 Nat.prime_three (by decide : Nat.Coprime 3 32) (1 : (ZMod 32)ˣ →* ℂˣ) hG m
    simpa only [MonoidHom.one_apply, Units.val_one, one_mul, show ((2 : ℤ) - 1) = 1 by norm_num,
      zpow_one, Nat.cast_ofNat] using h
  set H : modFormCharSpace (N := 32) 2 (1 : (ZMod 32)ˣ →* ℂˣ) :=
    ⟨heckeTNat 2 3 G, hTG⟩ + (4 : ℂ) • ⟨G, hG⟩ with hH
  have hH0 : modFormCharSpaceOneEquiv 32 2 H = 0 := by
    apply modForm32_eq_zero_of_coeff
    intro i hi
    have hfun : (⇑(modFormCharSpaceOneEquiv 32 2 H) : ℍ → ℂ) =
        ⇑(heckeTNat 2 3 G + (4 : ℂ) • G) := by
      rw [coe_modFormCharSpaceOneEquiv_apply]
      rfl
    have hc : coeff32 i (modFormCharSpaceOneEquiv 32 2 H) =
        (qExpansion 1 (heckeTNat 2 3 G)).coeff i + 4 * (qExpansion 1 G).coeff i := by
      rw [coeff32_apply, hfun, FunLike.coe_add, ModularForm.qExpansion_add one_pos
        (one_mem_strictPeriods_Gamma1_map 32) (heckeTNat 2 3 G) ((4 : ℂ) • G), map_add,
        FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
        (one_mem_strictPeriods_Gamma1_map 32) (4 : ℂ) G, PowerSeries.coeff_smul, smul_eq_mul]
    have hdiv : (if 3 ∣ i then 3 * coeff32 (i / 3) eisSTwist else 0) =
        (if 3 ∣ i then 3 * ((1 / 4 : ℂ) * ((shellsS.getD (i / 3) 0 : ℂ) -
          2 * (shellsSa.getD (i / 3) 0 : ℂ) + (shellsSab.getD (i / 3) 0 : ℂ))) else 0) := by
      split_ifs with h3
      · rw [coeff32_eisSTwist (i / 3) (by omega)]
      · rfl
    rw [hc, hrec, hcoeffG, hcoeffG, hcoeffG, coeff32_three_mul_eisSTwist i hi,
      coeff32_eisSTwist i hi, hdiv]
    interval_cases i <;>
      simp [shellsS, shellsSa, shellsSab, shells3S, shells3Sa, shells3Sab] <;> norm_num
  have hHz : H = 0 := (LinearEquiv.map_eq_zero_iff _).mp hH0
  have hval := congrArg Subtype.val hHz
  rw [hH] at hval
  simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero] at hval
  rw [eq_neg_of_add_eq_zero_left hval]
  exact (_root_.neg_smul (4 : ℂ) G).symm

/-- `f₃₂` is orthogonal to `eisSTwist`: the `T₃`-eigenvalues are `0` and `−4`. -/
theorem peterssonInnerCosetsMF_eta32_eisSTwist :
    peterssonInnerCosetsMF eta32FormGamma0 eisSTwist = 0 := by
  have h3 := heckeTCuspNat_prime_eta32 Nat.prime_three (by decide)
  rw [eta32Series_coeff_three, show (((0 : ℤ)) : ℂ) = (0 : ℂ) by norm_num] at h3
  exact peterssonInnerCosetsMF_Gamma0_eq_zero_of_hecke_ne (N := 32) (n := 3) 2 (by decide)
    eta32FormGamma0 eisSTwist h3 heckeTNat_three_eisSTwist (by norm_num)

/-! ## `n ≡ 1 (mod 8)`: the central value from the trace identity -/

/-- **The trace identity for `D = −4n`** (hypothesis of
`tunnell_waldspurger_mod8_eq_1_of_traceHeight`; not proved here):
`tr_{32|D| → 32}(Θ_K · E₁^{(32, D)}) = grossThetaS N₀₀ N₀₁ N₁₀ N₁₁`, where `N_{st}` is the number of
embeddings of `ℤ[√−n]` into `S` whose coordinates on `2(j+k)`, `2(j−k)` have parities `s`, `t`. -/
def TraceHeightS (n : ℕ) (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ)))
    [NeZero (-(4 * n : ℤ)).natAbs] : Prop :=
  traceMF 32 (32 * (-(4 * n : ℤ)).natAbs) (dvd_mul_right 32 (-(4 * n : ℤ)).natAbs)
      (thetaKE1Prod 32 hD_fund) =
    grossThetaS ((embSType n 0 0).ncard : ℚ) ((embSType n 0 1).ncard : ℚ)
      ((embSType n 1 0).ncard : ℚ) ((embSType n 1 1).ncard : ℚ)

/-- **Central value for `n ≡ 1 (mod 8)` from the trace identity**:
`√n · L(f₃₂, 1) · L(f₃₂ ⊗ χ_{−4n}, 1) = (π² / 2) · ⟪f₃₂, f₃₂⟫ · a(n)²` with
`a(n) = coeff_n (η(8z)η(16z)θ(2z))`, Tunnell's count for odd `n`. -/
theorem tunnell_waldspurger_mod8_eq_1_of_traceHeight {n : ℕ} (hn : n % 8 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ))) [NeZero (-(4 * n : ℤ)).natAbs]
    (hT : TraceHeightS n hD_fund) :
    (Real.sqrt (n : ℝ) : ℂ) * ModularForm.L two_pos eta32FormGamma0 1 *
        ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      ((Real.pi : ℂ) ^ 2 / 2) *
        peterssonInnerCosetsMF eta32FormGamma0 (CuspForm.toModularFormₗ eta32FormGamma0) *
        (((tunnellSeries 1).coeff n : ℤ) : ℂ) ^ 2 := by
  have hneg : (-(4 * n : ℤ)) < 0 := by omega
  have hnat : (-(4 * n : ℤ)).natAbs = 4 * n := by omega
  have hRS := petersson_trace_eq_central_L_product hneg hD_fund eta32FormGamma0
    isWeightTwoHeckeSeq_eta32FormGamma0 qExpansion_eta32FormGamma0_conj
  have hcount := two_mul_coeff_tunnellSeries_one_eq_embS hn
  have hswap := ncard_embSType_swap (n := n) (by omega)
  have hcountC : (((embSType n 0 0).ncard : ℚ) : ℂ) - (((embSType n 1 1).ncard : ℚ) : ℂ) =
      2 * (((tunnellSeries 1).coeff n : ℤ) : ℂ) := by
    have h := congrArg (fun t : ℤ ↦ (t : ℂ)) hcount
    push_cast at h ⊢
    linear_combination -h
  have hswapC : (((embSType n 0 1).ncard : ℚ) : ℂ) - (((embSType n 1 0).ncard : ℚ) : ℂ) = 0 := by
    rw [hswap]
    ring
  rw [TraceHeightS] at hT
  rw [hT, grossThetaS_eq, peterssonInnerCosetsMF_add_right, peterssonInnerCosetsMF_add_right,
    peterssonInnerCosetsMF_smul_right, peterssonInnerCosetsMF_smul_right,
    peterssonInnerCosetsMF_smul_right, peterssonInnerCosetsMF_eta32_eisS,
    peterssonInnerCosetsMF_eta32_eisSTwist, mul_zero, mul_zero, zero_add, zero_add,
    formS32_eq] at hRS
  have hsqrt : (Real.sqrt (((-(4 * n : ℤ)).natAbs : ℕ) : ℝ) : ℂ) =
      2 * (Real.sqrt (n : ℝ) : ℂ) := by
    have h : (((-(4 * n : ℤ)).natAbs : ℕ) : ℝ) = 2 ^ 2 * (n : ℝ) := by
      rw [hnat]; push_cast; ring
    rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    push_cast
    ring
  rw [hsqrt] at hRS
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set P := peterssonInnerCosetsMF eta32FormGamma0 (CuspForm.toModularFormₗ eta32FormGamma0)
  set L1 := ModularForm.L two_pos eta32FormGamma0 1
  set L2 := ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1
  have hN : (((((embSType n 0 0).ncard : ℚ) - ((embSType n 1 1).ncard : ℚ)) ^ 2 +
      (((embSType n 0 1).ncard : ℚ) - ((embSType n 1 0).ncard : ℚ)) ^ 2 : ℚ) : ℂ) =
      ((((embSType n 0 0).ncard : ℚ) : ℂ) - (((embSType n 1 1).ncard : ℚ) : ℂ)) ^ 2 +
      ((((embSType n 0 1).ncard : ℚ) : ℂ) - (((embSType n 1 0).ncard : ℚ) : ℂ)) ^ 2 := by
    push_cast
    ring
  rw [hN, hcountC, hswapC] at hRS
  have hmul := congrArg (((Real.pi : ℂ) ^ 2 / 8) * ·) hRS
  have hL : ((Real.pi : ℂ) ^ 2 / 8) *
      ((32 : ℂ) / (8 * (Real.pi : ℂ) ^ 2) * (2 * (Real.sqrt (n : ℝ) : ℂ)) * L1 * L2) =
      (Real.sqrt (n : ℝ) : ℂ) * L1 * L2 := by
    field_simp
    ring
  have hcastN : ((32 : ℕ) : ℂ) = 32 := by norm_num
  rw [hcastN, hL] at hmul
  rw [← hmul]
  ring

end TauTrack.GrossZagier.TunnellClasses
