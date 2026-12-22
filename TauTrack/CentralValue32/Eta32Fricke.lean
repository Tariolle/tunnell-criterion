
import TauTrack.CentralValue32.TwistFrickeLevel
import TauTrack.CentralValue32.CongruentCurveLFunction

set_option maxHeartbeats 1600000


/-!
`f₃₂ = η(4z)²η(8z)² = q ∏(1 − q^{4n})²(1 − q^{8n})²` is the newform of `y² = x³ − x`.

* `eta32Form_frickeGL_smul`: **`f₃₂(−1/(32z)) = −32 z² f₃₂(z)`**, from `η(−1/τ)² = −iτ η(τ)²`; the
  Fricke eigenvalue is `−1` and the root number `+1`.
* `eta32Form_vadd_quarter`: **`f₃₂(z + 1/4) = i f₃₂(z)`**: the `q`-expansion is supported on
  `n ≡ 1 (mod 4)`.
* `gForm`: **the translate `g(z) = ζ₈⁻¹ f₃₂(z + 1/8)`**, a cusp form on `Γ₀(64)` (conjugating
  `Γ₀(64)` by `z ↦ z + 1/8` lands in `Γ₀(32)`, because `d² ≡ 1 (mod 8)` for odd `d`). Its
  coefficients are `χ₈(n) aₙ(f₃₂)` (`qExpansion_gForm_coeff`): `g = f₃₂ ⊗ χ₈` is the newform of
  `y² = x³ − 4x` (conductor `64`).
* `gForm_frickeGL_smul`: **`g(−1/(64z)) = −64 z² g(z)`**: with `w = z − 1/8` and
  `u = W₃₂ w − 1/4`, `1/8 − 1/(64z) = W₃₂ u`, and three uses of `W₃₂` and the quarter shift give
  the relation.

These are the inputs of Birch's twisting lemma (`TwistFrickeLevel.lean`) for the twists of `f₃₂`
by odd characters (Tunnell's classes `n ≡ 5, 7 (mod 8)`) and of `g` by `χ_{−m}`, `m ≡ 3 (mod 4)`
(the class `n = 2m ≡ 6 (mod 8)`).
-/

open UpperHalfPlane hiding I
open Complex ModularForm TauCeti CongruenceSubgroup Matrix.SpecialLinearGroup
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped MatrixGroups ModularForm Pointwise

namespace TauTrack.CentralValue32

open TauTrack.S54 (eta32Form eta32Form_apply eta32Form_eq_prod eta32Series
  coeff_eta32Series_of_mod_four)
open TauTrack.GrossZagier.TunnellQuaternions (eta32FormGamma0 coe_eta32FormGamma0
  qExpansion_eta32FormGamma0_coeff)
open TauTrack.S75.TwistFricke (coe_frickeGL_smul)

/-! ### `W₃₂` and the quarter shift -/

theorem im_ofNat_mul_pos (c : ℕ) [NeZero c] (z : ℍ) : 0 < ((c : ℂ) * (z : ℂ)).im := by
  rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
  exact mul_pos (Nat.cast_pos.mpr (NeZero.pos c)) z.im_pos

/-- **`f₃₂(−1/(32z)) = −32 z² f₃₂(z)`**: the Fricke eigenvalue of `f₃₂` is `−1`. -/
theorem eta32Form_frickeGL_smul (z : ℍ) :
    eta32Form (frickeGL ℝ 32 • z) = -32 * (z : ℂ) ^ 2 * eta32Form z := by
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  rw [eta32Form_apply, eta32Form_apply, coe_frickeGL_smul]
  have h4 : (4 : ℂ) * (-1 / (((32 : ℕ) : ℂ) * z)) = -1 / ((8 : ℕ) * z) := by
    push_cast; field_simp; ring
  have h8 : (8 : ℂ) * (-1 / (((32 : ℕ) : ℂ) * z)) = -1 / ((4 : ℕ) * z) := by
    push_cast; field_simp; ring
  rw [h4, h8, TauCeti.ModularForm.eta_neg_one_div_sq (im_ofNat_mul_pos 8 z),
    TauCeti.ModularForm.eta_neg_one_div_sq (im_ofNat_mul_pos 4 z)]
  push_cast
  linear_combination (32 * (z : ℂ) ^ 2 * η (8 * (z : ℂ)) ^ 2 * η (4 * (z : ℂ)) ^ 2) * I_sq

/-- `q(z + 1/4) = i q(z)`. -/
theorem qParam_vadd_quarter (τ : ℍ) :
    Function.Periodic.qParam 1 ((((1 : ℝ) / 4) +ᵥ τ : ℍ) : ℂ) =
      I * Function.Periodic.qParam 1 (τ : ℂ) := by
  rw [coe_vadd, Function.Periodic.qParam, Function.Periodic.qParam]
  have h : cexp (2 * Real.pi * I * ((((1 : ℝ) / 4 : ℝ) : ℂ) + (τ : ℂ)) / ((1 : ℝ) : ℂ)) =
      cexp (Real.pi / 2 * I) * cexp (2 * Real.pi * I * (τ : ℂ) / ((1 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, Complex.exp_pi_div_two_mul_I]

/-- **The quarter shift**: `f₃₂(z + 1/4) = i f₃₂(z)`. -/
theorem eta32Form_vadd_quarter (τ : ℍ) :
    eta32Form (((1 : ℝ) / 4) +ᵥ τ) = I * eta32Form τ := by
  have hI4 : I ^ 4 = 1 := Complex.I_pow_four
  have hI8 : I ^ 8 = 1 := by rw [show 8 = 4 * 2 by norm_num, pow_mul, hI4, one_pow]
  rw [eta32Form_eq_prod, eta32Form_eq_prod, qParam_vadd_quarter, mul_pow, mul_pow, hI4, hI8,
    one_mul, one_mul]
  ring

/-- `f₃₂(z − 1/4) = −i f₃₂(z)`. -/
theorem eta32Form_vadd_neg_quarter (τ : ℍ) :
    eta32Form (((-1 : ℝ) / 4) +ᵥ τ) = -I * eta32Form τ := by
  have h := eta32Form_vadd_quarter (((-1 : ℝ) / 4) +ᵥ τ)
  rw [vadd_vadd, show (1 : ℝ) / 4 + (-1) / 4 = 0 by ring, zero_vadd] at h
  linear_combination I * h + eta32Form (((-1 : ℝ) / 4) +ᵥ τ) * I_sq

/-! ### The translate `g(z) = ζ₈⁻¹ f₃₂(z + 1/8)` on `Γ₀(64)` -/

/-- The translation `z ↦ z + 1/8`. -/
noncomputable abbrev shiftEighth : GL (Fin 2) ℝ := upperRightHom (((1 : ℤ) : ℝ) / (8 : ℕ))

/-- **Conjugating `Γ₀(64)` by `z ↦ z + 1/8` lands in `Γ₀(32)`**. -/
theorem Gamma0_sixtyFour_le_conjAct :
    (Gamma0 64).map (mapGL ℝ) ≤
      ConjAct.toConjAct shiftEighth⁻¹ • (Gamma0 32).map (mapGL ℝ) := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul]
  obtain ⟨c, hc⟩ : (64 : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 64).mp (Gamma0_mem.mp hγ)
  have hD : ((γ 1 1 : ℤ) : ZMod 8) ^ 2 = 1 := by
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      have h := γ.det_coe
      rwa [Matrix.det_fin_two] at h
    have h8 : ((γ 0 0 : ℤ) : ZMod 8) * ((γ 1 1 : ℤ) : ZMod 8) = 1 := by
      have h := congrArg (Int.cast : ℤ → ZMod 8) hdet
      rw [hc] at h
      push_cast at h
      rw [show (64 : ZMod 8) = 0 by decide, zero_mul, mul_zero, sub_zero] at h
      exact h
    have key : ∀ a d : ZMod 8, a * d = 1 → d ^ 2 = 1 := by decide
    exact key _ _ h8
  obtain ⟨γ', -, hC', -, heq⟩ := exists_upperRightHom_mul_mapGL_eq_mapGL_mul_upperRightHom γ
    (M := 8) (c := c) (a := 1) (a' := 1) (by rw [hc]; push_cast; ring) (by simp [hD])
  rw [heq, mul_inv_cancel_right]
  refine Subgroup.mem_map_of_mem _ ?_
  rw [Gamma0_mem, hC', hc, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨2 * c, by push_cast; ring⟩

/-- `ζ₈ = e^{πi/4}`. -/
noncomputable abbrev zeta8 : ℂ := cexp (Real.pi * I / 4)

theorem zeta8_ne_zero : zeta8 ≠ 0 := Complex.exp_ne_zero _

/-- **`g = f₃₂ ⊗ χ₈`, the newform of `y² = x³ − 4x`**: `g(z) = ζ₈⁻¹ f₃₂(z + 1/8)` on `Γ₀(64)`. -/
noncomputable def gForm : CuspForm ((Gamma0 64).map (mapGL ℝ)) 2 :=
  zeta8⁻¹ • CuspForm.restrict Gamma0_sixtyFour_le_conjAct
    (CuspForm.translate eta32FormGamma0 shiftEighth)

theorem gForm_apply (τ : ℍ) : gForm τ = zeta8⁻¹ * eta32Form (((1 : ℝ) / 8) +ᵥ τ) := by
  have htr : ⇑(CuspForm.translate eta32FormGamma0 shiftEighth) =
      ⇑eta32FormGamma0 ∣[(2 : ℤ)] shiftEighth := rfl
  simp only [gForm, FunLike.coe_smul, Pi.smul_apply, CuspForm.coe_restrict,
    htr, ModularForm.slash_upperRightHom_apply, coe_eta32FormGamma0,
    smul_eq_mul]
  norm_num

/-- **`g(−1/(64z)) = −64 z² g(z)`**. -/
theorem gForm_frickeGL_smul (z : ℍ) :
    gForm (frickeGL ℝ 64 • z) = -64 * (z : ℂ) ^ 2 * gForm z := by
  set w : ℍ := ((-1 : ℝ) / 8) +ᵥ z with hw
  set u : ℍ := ((-1 : ℝ) / 4) +ᵥ (frickeGL ℝ 32 • w) with hu
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  have hw0 : (w : ℂ) ≠ 0 := ne_zero w
  have hu0 : (u : ℂ) ≠ 0 := ne_zero u
  have hwc : (w : ℂ) = -1 / 8 + z := by rw [hw, coe_vadd]; push_cast; ring
  have huc : (u : ℂ) = -1 / 4 + -1 / (32 * w) := by
    rw [hu, coe_vadd, coe_frickeGL_smul]; push_cast; ring
  have huw : (u : ℂ) * w = -(z : ℂ) / 4 := by
    have h32 : (-1 : ℂ) / (32 * w) * w = -1 / 32 := by field_simp
    rw [huc, add_mul, h32, hwc]
    ring
  have hpt : ((1 : ℝ) / 8) +ᵥ (frickeGL ℝ 64 • z) = frickeGL ℝ 32 • u := by
    apply UpperHalfPlane.ext
    have h32u : ((32 : ℕ) : ℂ) * u = -8 * z / w := by
      rw [eq_div_iff hw0]
      push_cast
      linear_combination 32 * huw
    rw [coe_vadd, coe_frickeGL_smul, coe_frickeGL_smul, h32u,
      show (-1 : ℂ) / (-8 * z / w) = w / (8 * z) by field_simp, hwc]
    push_cast
    field_simp
    ring
  have hwq : ((1 : ℝ) / 4) +ᵥ w = ((1 : ℝ) / 8) +ᵥ z := by
    rw [hw, vadd_vadd]
    norm_num
  have h1 := eta32Form_frickeGL_smul u
  have h2 := eta32Form_vadd_neg_quarter (frickeGL ℝ 32 • w)
  rw [← hu] at h2
  have h3 := eta32Form_frickeGL_smul w
  have h4 := eta32Form_vadd_quarter w
  rw [hwq] at h4
  rw [gForm_apply, gForm_apply, hpt, h1, h2, h3, h4]
  linear_combination (-1024 * I * zeta8⁻¹ * eta32Form w * ((u : ℂ) * w - z / 4)) * huw

/-! ### The `q`-expansion of `g` -/

theorem qParam_vadd_eighth (τ : ℍ) :
    Function.Periodic.qParam 1 ((((1 : ℝ) / 8) +ᵥ τ : ℍ) : ℂ) =
      zeta8 * Function.Periodic.qParam 1 (τ : ℂ) := by
  rw [coe_vadd, Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `ζ₈⁻¹ ζ₈ⁿ aₙ(f₃₂) = χ₈(n) aₙ(f₃₂)`: the coefficients live on `n ≡ 1 (mod 4)`, where
`ζ₈^{n−1} = χ₈(n)`. -/
theorem zeta8_inv_mul_pow_mul_coeff (n : ℕ) :
    zeta8⁻¹ * zeta8 ^ n * ((eta32Series.coeff n : ℤ) : ℂ) =
      (ZMod.χ₈ (n : ZMod 8) : ℂ) * ((eta32Series.coeff n : ℤ) : ℂ) := by
  by_cases h4 : n % 4 = 1
  · have hζ8 : zeta8 ^ 8 = 1 := by
      rw [zeta8, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
      congr 1
      push_cast
      ring
    have hζ4 : zeta8 ^ 4 = -1 := by
      rw [zeta8, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
      congr 1
      push_cast
      ring
    have hpow : zeta8 ^ n = zeta8 ^ (n % 8) := by
      conv_lhs => rw [← Nat.mod_add_div n 8, pow_add, pow_mul, hζ8, one_pow, mul_one]
    have hχ := ZMod.χ₈_nat_eq_if_mod_eight n
    rcases (by omega : n % 8 = 1 ∨ n % 8 = 5) with h | h
    · rw [hpow, h, hχ, ite_eq_right (by omega), ite_eq_left (by omega), pow_one,
        inv_mul_cancel₀ zeta8_ne_zero]
      push_cast
      ring
    · rw [hpow, h, hχ, ite_eq_right (by omega), ite_eq_right (by omega), show 5 = 4 + 1 from rfl, pow_add,
        hζ4, pow_one]
      field_simp [zeta8_ne_zero]
      push_cast
      ring
  · rw [coeff_eta32Series_of_mod_four h4]
    simp

/-- **The coefficients of `g`**: `aₙ(g) = χ₈(n) aₙ(f₃₂)`. -/
theorem qExpansion_gForm_coeff (n : ℕ) :
    (qExpansion 1 gForm).coeff n =
      (ZMod.χ₈ (n : ZMod 8) : ℂ) * ((eta32Series.coeff n : ℤ) : ℂ) := by
  have : Fact (IsCusp OnePoint.infty ((Gamma0 32).map (mapGL ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (one_mem_strictPeriods_Gamma0_map 32)⟩
  have key : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ ((ZMod.χ₈ (m : ZMod 8) : ℂ) *
      ((eta32Series.coeff m : ℤ) : ℂ)) • Function.Periodic.qParam 1 (τ : ℂ) ^ m) (gForm τ) := by
    intro τ
    rw [gForm_apply]
    have h := (ModularForm.hasSum_qExpansion (f := eta32FormGamma0) one_pos
      (one_mem_strictPeriods_Gamma0_map 32) (((1 : ℝ) / 8) +ᵥ τ)).mul_left zeta8⁻¹
    have hval : eta32FormGamma0 (((1 : ℝ) / 8) +ᵥ τ) = eta32Form (((1 : ℝ) / 8) +ᵥ τ) := by
      rw [coe_eta32FormGamma0]
    rw [hval] at h
    refine h.congr_fun fun m ↦ ?_
    rw [qExpansion_eta32FormGamma0_coeff, qParam_vadd_eighth, mul_pow, smul_eq_mul,
      ← zeta8_inv_mul_pow_mul_coeff]
    ring
  exact (ModularFormClass.qExpansion_coeff_unique one_pos (one_mem_strictPeriods_Gamma0_map 64)
    key n).symm

end TauTrack.CentralValue32
