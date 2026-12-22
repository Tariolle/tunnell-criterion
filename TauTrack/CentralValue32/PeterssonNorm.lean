
import TauTrack.CentralValue32.ThetaTrace
import TauTrack.CentralValue32.CentralValue

set_option maxHeartbeats 1600000


/-!
With `f₃₂ = η(4z)²η(8z)²` (`eta32FormGamma0`), `⟨·,·⟩` the Petersson product
`peterssonInnerCosetsMF` on `Γ₀(32)` and `ϖ` the lemniscate constant:

* **`peterssonNorm_eta32`**: `⟨f₃₂, f₃₂⟩ = ϖ²/(8π²)`.

The proof applies the Rankin–Selberg theorem
`RankinSelbergOne.petersson_trace_eq_central_L_product` at level `N = 32` and discriminant
`D = −4`:

`⟨f₃₂, tr_{128 → 32}(Θ · E₁^{(32, −4)})⟩ = (32/8π²)·√4·L(f₃₂, 1)·L(f₃₂ ⊗ χ₋₄, 1)`,

`Θ = 1/4 + Σ r(n) qⁿ` the theta series of `ℚ(i)`.

* Right side: `f₃₂ ⊗ χ₋₄ = f₃₂` (`twistChiD_neg_four_eta32_apply`: the coefficients of `f₃₂` are
  supported on `n ≡ 1 (mod 4)`), and `L(f₃₂, 1) = ϖ/4` (`centralValue32`).
* Left side: the trace is `32·Θ(z)·Θ(8z)` (`thetaTrace32`, `coeff32_thetaTrace32`, from
  `ThetaTrace.lean`). The form `32·Θ(z)·Θ(8z) − 4·f₃₂` (`eisPart32`) satisfies `T₅ g = 6·g`
  (`heckeTNat_five_eisPart32`: both sides lie in `M₂(Γ₀(32))`, and their first nine coefficients
  agree, the Sturm bound `modForm32_eq_zero_of_coeff`), while `T₅ f₃₂ = −2·f₃₂`; so it is
  orthogonal to `f₃₂`, and `⟨f₃₂, 32·Θ(z)·Θ(8z)⟩ = 4·⟨f₃₂, f₃₂⟩`
  (`peterssonInnerCosetsMF_eta32_thetaTrace32`).

Hence `4·⟨f₃₂, f₃₂⟩ = (8/π²)·(ϖ/4)²`.

The integer tables: `thetaInt4 n = r₂(n)` (`4·Θ = Σ r₂(n) qⁿ`), and
`traceInt4 k = 2·Σ_j r₂(k − 8j)·r₂(j)`, the coefficients of `32·Θ(z)·Θ(8z)`. The numerical checks
are in `scripts/numerics/petersson_norm_32.py`.
-/

open Complex ModularForm UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossTraceAllD
open TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.GrossZagier.GrossProjections
open HeckeRing.GL2 TauCeti TauCeti.ModularForm TauCeti.EisensteinSeries
open scoped MatrixGroups

namespace TauTrack.CentralValue32

/-! ### The discriminant `−4` -/

/-- `−4` is a fundamental discriminant. -/
theorem isFundamentalDiscr_neg_four : Int.IsFundamentalDiscr (-4) := by
  refine Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inr ⟨by decide, ?_, by decide⟩)
  rw [show (-4 : ℤ) / 4 = -1 by decide]
  exact isUnit_one.neg.squarefree

instance : NeZero (-4 : ℤ).natAbs := ⟨by decide⟩

/-- The character `χ₋₄` on natural numbers, with integer values. -/
def chi4Int (d : ℕ) : ℤ := if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0

/-- `χ₋₄(d) = chi4Int d`. -/
theorem chiD_neg_four_natCast (d : ℕ) :
    chiD isFundamentalDiscr_neg_four ((d : ℕ) : ZMod (-4 : ℤ).natAbs) = (chi4Int d : ℂ) := by
  have h3 : chiD isFundamentalDiscr_neg_four ((3 : ℕ) : ZMod (-4 : ℤ).natAbs) = -1 := by
    dsimp [chiD]
    rw [TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
    have := TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_four_three
      isFundamentalDiscr_neg_four
    simpa using congrArg (Int.cast : ℤ → ℂ) this
  have hmod : ((d : ℕ) : ZMod (-4 : ℤ).natAbs) = ((d % 4 : ℕ) : ZMod (-4 : ℤ).natAbs) :=
    (ZMod.natCast_mod d 4).symm
  have hlt : d % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have heven : ∀ m : ℕ, m % 2 = 0 →
      chiD isFundamentalDiscr_neg_four ((m : ℕ) : ZMod (-4 : ℤ).natAbs) = 0 := by
    intro m hm
    refine MulChar.map_nonunit _ ?_
    rw [ZMod.isUnit_iff_coprime]
    intro hcop
    have h2 : 2 ∣ Nat.gcd m (-4 : ℤ).natAbs :=
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hm) (by decide)
    rw [hcop] at h2
    omega
  rw [hmod, chi4Int]
  interval_cases h : d % 4
  · simpa using heven 0 rfl
  · simp
  · simpa using heven 2 rfl
  · simpa using h3

local notation "hD4" => isFundamentalDiscr_neg_four

/-- Four times the `n`-th Fourier coefficient of `Θ_{ℚ(i)} = 1/4 + Σ r(n) qⁿ`: the number of
representations of `n` as a sum of two squares. -/
def thetaInt4 (n : ℕ) : ℤ := if n = 0 then 1 else 4 * ∑ d ∈ n.divisors, chi4Int d

/-- `B_{1, χ₋₄} = −1/2`. -/
theorem generalizedBernoulli_one_chiD_neg_four :
    (chiD hD4).generalizedBernoulli 1 = -1 / 2 := by
  rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one (chiD_ne_one (by norm_num) hD4)]
  have hU : (Finset.univ : Finset (ZMod (-4 : ℤ).natAbs)) = {0, 1, 2, 3} := by decide
  rw [hU]
  have h0 := chiD_neg_four_natCast 0
  have h1 := chiD_neg_four_natCast 1
  have h2 := chiD_neg_four_natCast 2
  have h3 := chiD_neg_four_natCast 3
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2 h3
  have hv1 : (1 : ZMod (-4 : ℤ).natAbs).val = 1 := by decide
  have hv3 : (3 : ZMod (-4 : ℤ).natAbs).val = 3 := by decide
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, h0, h1, h2, h3, hv1, hv3]
  norm_num [chi4Int]

/-- The Fourier coefficients of `Θ_{ℚ(i)}` are `thetaInt4 n / 4`. -/
theorem qExpansion_thetaK_neg_four_coeff (n : ℕ) :
    (qExpansion 1 (thetaK hD4)).coeff n = (thetaInt4 n : ℂ) / 4 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [qExpansion_thetaK_coeff_zero (by norm_num) hD4, generalizedBernoulli_one_chiD_neg_four]
    norm_num [thetaInt4]
  · rw [qExpansion_thetaK_coeff (by norm_num) hD4 hn, rK]
    simp only [chiD_neg_four_natCast, thetaInt4, hn, ↓reduceIte]
    push_cast
    ring

/-! ### The trace form -/

/-- `[Γ₀(32) : Γ₀(128)] = 4`. -/
theorem relIndex_Gamma0_128_32 :
    (Gamma0 (32 * (-4 : ℤ).natAbs)).relIndex (Gamma0 32) = (-4 : ℤ).natAbs := by
  have h := Subgroup.relIndex_mul_index
    (Gamma0_le_Gamma0_of_dvd (show 2 ^ 5 ∣ 2 ^ 7 by norm_num))
  rw [Gamma0_prime_power_index 2 Nat.prime_two 5 (by norm_num),
    Gamma0_prime_power_index 2 Nat.prime_two 7 (by norm_num)] at h
  have h128 : 32 * (-4 : ℤ).natAbs = 2 ^ 7 := by decide
  have h4 : (-4 : ℤ).natAbs = 4 := by decide
  have h32 : (32 : ℕ) = 2 ^ 5 := by norm_num
  rw [h128, h4, h32]
  omega

/-- The only prime dividing `32` is `2`. -/
theorem prime_dvd_32 {p : ℕ} (hp : p.Prime) (h : p ∣ 32) : p = 2 :=
  (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 5 from h))

/-- The trace `tr_{128 → 32}(Θ_{ℚ(i)} · E₁^{(32, −4)}) = 32·Θ(z)·Θ(8z)` in `M₂(Γ₀(32))`. -/
noncomputable def thetaTrace32 : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  traceMF 32 (32 * (-4 : ℤ).natAbs) (dvd_mul_right 32 _) (thetaKE1Prod 32 hD4)

/-- The Fourier coefficients of `32·Θ(z)·Θ(8z)`. -/
def traceInt4 (k : ℕ) : ℤ :=
  2 * ∑ j ∈ Finset.range (k / 8 + 1), thetaInt4 (k - 8 * j) * thetaInt4 j

/-- The `k`-th Fourier coefficient of `thetaTrace32` is `traceInt4 k`. -/
theorem coeff32_thetaTrace32 (k : ℕ) : coeff32 k thetaTrace32 = (traceInt4 k : ℂ) := by
  rw [coeff32_apply, thetaTrace32,
    qExpansion_traceMF_thetaKE1Prod_coeff (e := 8) (by norm_num) hD4 (by decide)
      (fun p hp h ↦ by rw [prime_dvd_32 hp h]; decide) relIndex_Gamma0_128_32 k]
  simp only [qExpansion_thetaK_neg_four_coeff, traceInt4]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### The Hecke operator `T₅` -/

open TauTrack.S54 (eta32Series) in
/-- `a₅(f₃₂) = −2`. -/
theorem coeff_eta32Series_five : eta32Series.coeff 5 = -2 := by
  have h := TauTrack.S54.coeff_eta32Series_prime (p := 5) (by decide) (m₀ := 1) (k := 1)
    (by norm_num) (by norm_num)
  linarith

open TauTrack.S54 (eta32Series) in
/-- `a₂₅(f₃₂) = −1`. -/
theorem coeff_eta32Series_twentyFive : eta32Series.coeff 25 = -1 := by
  have h := TauTrack.S56.hecke32_prime_pow Nat.prime_five (by decide) 0
  rw [pow_zero, zero_add, pow_one, TauTrack.S56.coeff_eta32Series_one,
    coeff_eta32Series_five] at h
  rw [show (25 : ℕ) = 5 ^ (0 + 2) by norm_num, h]
  norm_num

/-- `T₅ f₃₂ = −2·f₃₂`. -/
theorem heckeTCuspNat_five_eta32FormGamma0 :
    heckeTCuspNat (N := 32) 2 5 (_hn := ⟨Nat.prime_five.ne_zero⟩)
        (CuspForm.restrict (Subgroup.map_mono (Gamma1_in_Gamma0 32)) eta32FormGamma0) =
      (-2 : ℂ) • CuspForm.restrict (Subgroup.map_mono (Gamma1_in_Gamma0 32))
        eta32FormGamma0 := by
  set F := CuspForm.restrict (Subgroup.map_mono (Gamma1_in_Gamma0 32)) eta32FormGamma0
  have hF : F ∈ cuspFormCharSpace (N := 32) 2 (1 : (ZMod 32)ˣ →* ℂˣ) :=
    restrict_mem_cuspFormCharSpace_one eta32FormGamma0
  rw [heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul Nat.prime_five (by decide) hF]
  intro m
  have hcoeff : ∀ k : ℕ, (qExpansion 1 F).coeff k =
      ((TauTrack.S54.eta32Series.coeff k : ℤ) : ℂ) := fun k ↦ by
    have heq : (⇑F : ℍ → ℂ) = ⇑eta32FormGamma0 := rfl
    rw [← qExpansion_eta32FormGamma0_coeff k, heq]
  simp only [hcoeff, MonoidHom.one_apply, Units.val_one, one_mul,
    show ((2 : ℤ) - 1) = 1 by norm_num, zpow_one]
  have h5 := coeff_eta32Series_five
  by_cases hm5 : 5 ∣ m
  · obtain ⟨k, rfl⟩ := hm5
    have hdiv : 5 * k / 5 = k := Nat.mul_div_right k (by norm_num)
    simp only [dvd_mul_right, hdiv, ↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0
      simp [TauTrack.S56.coeff_eta32Series_zero]
    · have hrec := TauTrack.S56.hecke32_prime_pow Nat.prime_five (by decide)
      have hord := Nat.ordProj_mul_ordCompl_eq_self k 5
      set e := k.factorization 5
      set r := k / 5 ^ e
      have hr_cop : Nat.Coprime 5 r :=
        Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr (Nat.not_dvd_ordCompl (by decide) hk0)
      have hr_pow_cop : ∀ n : ℕ, Nat.Coprime (5 ^ n) r := fun n ↦ hr_cop.pow_left n
      have hk_eq : k = 5 ^ e * r := hord.symm
      have h5k_eq : 5 * k = 5 ^ (e + 1) * r := by rw [hk_eq]; ring
      have h25k_eq : 5 * (5 * k) = 5 ^ (e + 2) * r := by rw [hk_eq]; ring
      rw [h25k_eq, h5k_eq, hk_eq,
        TauTrack.S56.hecke32_mul (hr_pow_cop (e + 2)),
        TauTrack.S56.hecke32_mul (hr_pow_cop (e + 1)),
        TauTrack.S56.hecke32_mul (hr_pow_cop e),
        hrec e, h5]
      push_cast
      ring
  · have hcop : Nat.Coprime 5 m := Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr hm5
    simp only [hm5, ↓reduceIte, sub_zero]
    rw [TauTrack.S56.hecke32_mul hcop, h5]
    push_cast
    ring

/-- The part of `32·Θ(z)·Θ(8z)` complementary to the cusp form: `32·Θ(z)·Θ(8z) − 4·f₃₂`. -/
noncomputable def eisPart32 : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  thetaTrace32 - (4 : ℂ) • CuspForm.toModularFormₗ eta32FormGamma0

/-- The `k`-th Fourier coefficient of `eisPart32` is `traceInt4 k − 4·a_k(f₃₂)`. -/
theorem coeff32_eisPart32 (k : ℕ) :
    coeff32 k eisPart32 =
      (traceInt4 k : ℂ) - 4 * ((TauTrack.S54.eta32Series.coeff k : ℤ) : ℂ) := by
  rw [eisPart32, map_sub, map_smul, coeff32_thetaTrace32, smul_eq_mul, coeff32_apply]
  congr 2
  exact qExpansion_eta32FormGamma0_coeff k

/-- `T₅` acts on `32·Θ(z)·Θ(8z) − 4·f₃₂` by `6 = 1 + 5`. -/
theorem heckeTNat_five_eisPart32 :
    heckeTNat (N := 32) 2 5 (_hn := ⟨Nat.prime_five.ne_zero⟩)
        (ModularForm.restrict (Subgroup.map_mono (Gamma1_in_Gamma0 32)) eisPart32) =
      (6 : ℂ) • ModularForm.restrict (Subgroup.map_mono (Gamma1_in_Gamma0 32)) eisPart32 := by
  set F : ModularForm ((Gamma1 32).map (mapGL ℝ)) 2 :=
    ModularForm.restrict (Subgroup.map_mono (Gamma1_in_Gamma0 32)) eisPart32 with hFdef
  have hF : F ∈ modFormCharSpace 2 (1 : (ZMod 32)ˣ →* ℂˣ) :=
    (mem_modFormCharSpace_one_iff _).mpr fun γ hγ ↦ by
      rw [ModularForm.coe_restrict]
      exact SlashInvariantFormClass.slash_action_eq _ γ hγ
  have hTF := heckeTNat_mem_modFormCharSpace (k := 2) (χ := 1) Nat.prime_five hF
  have hFcoeff : ∀ k : ℕ, (qExpansion 1 F).coeff k = coeff32 k eisPart32 := fun k ↦ rfl
  have hzero : modFormCharSpaceOneEquiv 32 2 ⟨_, hTF⟩ - (6 : ℂ) • eisPart32 = 0 := by
    apply modForm32_eq_zero_of_coeff
    intro i hi
    rw [map_sub, map_smul, smul_eq_mul]
    have hT : coeff32 i (modFormCharSpaceOneEquiv 32 2 ⟨_, hTF⟩) =
        coeff32 (5 * i) eisPart32 +
          if 5 ∣ i then 5 * coeff32 (i / 5) eisPart32 else 0 := by
      rw [coeff32_apply, coe_modFormCharSpaceOneEquiv_apply]
      change (qExpansion 1
        ⇑(heckeTNat (N := 32) 2 5 (_hn := ⟨Nat.prime_five.ne_zero⟩) F)).coeff i = _
      rw [heckeTNat_def,
        qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace
          2 Nat.prime_five (by decide) 1 hF i, hFcoeff, hFcoeff]
      simp
    rw [hT]
    simp only [coeff32_eisPart32]
    have e0 := TauTrack.S56.coeff_eta32Series_zero
    have e1 := TauTrack.S56.coeff_eta32Series_one
    have e5 := coeff_eta32Series_five
    have e25 := coeff_eta32Series_twentyFive
    have ez : ∀ n : ℕ, n % 4 ≠ 1 → TauTrack.S54.eta32Series.coeff n = 0 :=
      fun n hn ↦ TauTrack.S54.coeff_eta32Series_of_mod_four hn
    have t0 : traceInt4 0 = 2 := by decide
    have t1 : traceInt4 1 = 8 := by decide
    have t2 : traceInt4 2 = 8 := by decide
    have t3 : traceInt4 3 = 0 := by decide
    have t4 : traceInt4 4 = 8 := by decide
    have t5 : traceInt4 5 = 16 := by decide
    have t6 : traceInt4 6 = 0 := by decide
    have t7 : traceInt4 7 = 0 := by decide
    have t8 : traceInt4 8 = 16 := by decide
    have t10 : traceInt4 10 = 48 := by decide
    have t15 : traceInt4 15 = 0 := by decide
    have t20 : traceInt4 20 = 48 := by decide
    have t25 : traceInt4 25 = 120 := by decide
    have t30 : traceInt4 30 = 0 := by decide
    have t35 : traceInt4 35 = 0 := by decide
    have t40 : traceInt4 40 = 96 := by decide
    interval_cases i
    · norm_num [t0, e0]
    · norm_num [t1, t5, e1, e5]
    · norm_num [t2, t10, ez 2 (by decide), ez 10 (by decide)]
    · norm_num [t3, t15, ez 3 (by decide), ez 15 (by decide)]
    · norm_num [t4, t20, ez 4 (by decide), ez 20 (by decide)]
    · norm_num [t5, t25, t1, e5, e25, e1]
    · norm_num [t6, t30, ez 6 (by decide), ez 30 (by decide)]
    · norm_num [t7, t35, ez 7 (by decide), ez 35 (by decide)]
    · norm_num [t8, t40, ez 8 (by decide), ez 40 (by decide)]
  have hcoe : (⇑(modFormCharSpaceOneEquiv 32 2 ⟨_, hTF⟩) : ℍ → ℂ) =
      ⇑(heckeTNat (N := 32) 2 5 (_hn := ⟨Nat.prime_five.ne_zero⟩) F) :=
    coe_modFormCharSpaceOneEquiv_apply _
  ext τ
  have hτ := congrArg (fun g : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 ↦ g τ) hzero
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_zero, Pi.zero_apply] at hτ
  rw [hcoe] at hτ
  have h6 : ((6 : ℂ) • F) τ = ((6 : ℂ) • eisPart32) τ := rfl
  rw [h6]
  linear_combination hτ

/-- `32·Θ(z)·Θ(8z) = (32·Θ(z)·Θ(8z) − 4·f₃₂) + 4·f₃₂`. -/
theorem thetaTrace32_eq_eisPart32_add :
    thetaTrace32 = eisPart32 + (4 : ℂ) • CuspForm.toModularFormₗ eta32FormGamma0 := by
  rw [eisPart32, sub_add_cancel]

/-- `⟨f₃₂, 32·Θ(z)·Θ(8z)⟩ = 4·⟨f₃₂, f₃₂⟩`. -/
theorem peterssonInnerCosetsMF_eta32_thetaTrace32 :
    peterssonInnerCosetsMF eta32FormGamma0 thetaTrace32 =
      4 * peterssonInnerCosetsMF eta32FormGamma0 (CuspForm.toModularFormₗ eta32FormGamma0) := by
  have h0 : peterssonInnerCosetsMF eta32FormGamma0 eisPart32 = 0 :=
    peterssonInnerCosetsMF_Gamma0_eq_zero_of_hecke_ne (N := 32) (n := 5) 2 (by decide)
      eta32FormGamma0 eisPart32 heckeTCuspNat_five_eta32FormGamma0 heckeTNat_five_eisPart32
      (by norm_num [map_ofNat])
  rw [thetaTrace32_eq_eisPart32_add, peterssonInnerCosetsMF_add_right, h0, zero_add,
    peterssonInnerCosetsMF_smul_right]

/-! ### The twist by `χ₋₄` and the Petersson norm -/

/-- `f₃₂ ⊗ χ₋₄ = f₃₂`: the coefficients of `f₃₂` are supported on `n ≡ 1 (mod 4)`. -/
theorem twistChiD_neg_four_eta32_apply (τ : ℍ) :
    twistChiD 32 hD4 eta32FormGamma0 τ = eta32FormGamma0 τ := by
  have h1 := ModularForm.hasSum_qExpansion (f := twistChiD 32 hD4 eta32FormGamma0) one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map _) τ
  have h2 := ModularForm.hasSum_qExpansion (f := eta32FormGamma0) one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map 32) τ
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  rw [qExpansion_twistChiD_coeff, chiD_neg_four_natCast, qExpansion_eta32FormGamma0_coeff]
  by_cases hn : n % 4 = 1
  · simp [chi4Int, hn]
  · simp [TauTrack.S54.coeff_eta32Series_of_mod_four hn]

/-- `L(f₃₂ ⊗ χ₋₄, 1) = L(f₃₂, 1)`. -/
theorem L_twistChiD_neg_four_eta32 :
    ModularForm.L two_pos (twistChiD 32 hD4 eta32FormGamma0) 1 =
      ModularForm.L two_pos eta32FormGamma0 1 := by
  rw [ModularForm.L_apply_of_ne_zero _ _ one_ne_zero,
    ModularForm.L_apply_of_ne_zero _ _ one_ne_zero, CuspForm.Λ_eq_mellin, CuspForm.Λ_eq_mellin]
  simp only [twistChiD_neg_four_eta32_apply]

open TauCeti.Real in
/-- **The Petersson norm of `f₃₂ = η(4z)²η(8z)²`**: `⟨f₃₂, f₃₂⟩ = ϖ²/(8π²)`, `ϖ` the lemniscate
constant. -/
theorem peterssonNorm_eta32 :
    peterssonInnerCosetsMF eta32FormGamma0 (CuspForm.toModularFormₗ eta32FormGamma0) =
      ((lemniscateConstant ^ 2 / (8 * Real.pi ^ 2) : ℝ) : ℂ) := by
  have hRS := petersson_trace_eq_central_L_product (N := 32) (D := -4) (by norm_num) hD4
    eta32FormGamma0 isWeightTwoHeckeSeq_eta32FormGamma0 qExpansion_eta32FormGamma0_conj
  rw [L_twistChiD_neg_four_eta32, centralValue32] at hRS
  have h4 := peterssonInnerCosetsMF_eta32_thetaTrace32
  rw [thetaTrace32, hRS] at h4
  have hsqrt : Real.sqrt (((-4 : ℤ).natAbs : ℕ) : ℝ) = 2 := by
    rw [show (((-4 : ℤ).natAbs : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at h4
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast at h4 ⊢
  field_simp at h4 ⊢
  linear_combination (-1 / 64 : ℂ) * h4

end TauTrack.CentralValue32
