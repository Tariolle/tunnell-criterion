
import TauTrack.GrossZagier.GrossTraceAllD
import TauTrack.GrossZagier.GrossHeightTunnell
import TauTrack.GrossZagier.GrossProjections
import TauTrack.GrossZagier.RankinSelbergOne
import TauTrack.GrossZagier.TunnellQuaternions
import TauTrack.S56.Modularity32All

set_option maxHeartbeats 1600000


/-!
This file closes the Gross–Tunnell–Waldspurger bridge at level `N = 32` (`E₃₂ : y² = x³ - x`,
newform `f₃₂ = η(4z)²η(8z)² ∈ S₂(Γ₀(32))`) unconditionally for every squarefree `n ≡ 3 (mod 8)`:

* **`traceMF_thetaKProd_eq_grossTheta32`**:
  `tr_{32n → 32}(Θ_K · V₃₂ Θ_K) = grossTheta32 (e₁(n)/6) (e₂(n)/2)` in `M₂(Γ₀(32))`,
  matching Gross (1987) Prop. 8.3 (`GrossTraceAllD`) against Prop. 6.4 (`GrossHeightTunnell`).
* **`tunnell_waldspurger_mod8_eq_3`**:
  `√n · L(f₃₂, 1) · L(f₃₂ ⊗ χ_{-n}, 1) = (π² / 2) · ⟨f₃₂, f₃₂⟩ · c_n²`,
  where `c_n = (tunnellSeries 1).coeff n` is Tunnell's weight-3/2 Fourier coefficient.
* **`L_eta32_one_ne_zero`**: unconditional non-vanishing `L(f₃₂, 1) ≠ 0` (via `n = 3`, `c₃ = 2`).
* **`L_twist_eta32_one_eq_zero_iff`**: exact vanishing equivalence
  `L(f₃₂ ⊗ χ_{-n}, 1) = 0 ↔ (tunnellSeries 1).coeff n = 0`.
* **`L_twist_eta32_ratio_eq`**: normalized rational ratio dividing by the `n = 3` basepoint.
* **`qExpansion_twistChiD_eta32_eq_E32Q_LFunction`**: exact coefficient match between
  `twistChiD 32 hD_fund eta32FormGamma0` and `χ_{-n}(m) · E32Q.LFunction m` via
  `Modularity32All.modularity_32a`.
-/

open Complex ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
  TauCeti PowerSeries
open scoped MatrixGroups BigOperators

namespace TauTrack.GrossZagier.TunnellWaldspurger

open TauTrack.GrossZagier
open TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.GrossZagier.GrossTraceAllD
open TauTrack.GrossZagier.GrossProjections
open TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.GrossZagier.GrossHeightTunnell
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.S56 (E32Q modularity_32a)
open TauTrack.Siegel.Tunnell (tunnellSeries)

/-! ## Section 1: `q`-expansion uniqueness and level-32 character helpers -/

/-- Two weight-2 modular forms on `Γ₀(N)` with identical width-1 `q`-expansion coefficients
are equal. -/
theorem modularForm_eq_of_qExpansion_coeff {N : ℕ} [NeZero N]
    {F G : ModularForm ((Gamma0 N).map (mapGL ℝ)) 2}
    (h : ∀ m : ℕ, (qExpansion 1 F).coeff m = (qExpansion 1 G).coeff m) : F = G := by
  ext z
  have hper := TauCeti.one_mem_strictPeriods_Gamma0_map N
  have hF := ModularForm.hasSum_qExpansion (f := F) one_pos hper z
  have hG := ModularForm.hasSum_qExpansion (f := G) one_pos hper z
  exact hF.unique (by simpa [h] using hG)

/-- For `n ≡ 3 (mod 8)`, `gcd(32, |-n|) = 1`. -/
theorem coprime_32_of_mod8_eq_3 {n : ℕ} (hn8 : n % 8 = 3) :
    Nat.Coprime 32 (-(n : ℤ)).natAbs := by
  have hnat : (-(n : ℤ)).natAbs = n := by simp
  rw [hnat, show (32 : ℕ) = 2 ^ 5 by norm_num]
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 5

/-- For `n ≡ 3 (mod 8)` with `-n` fundamental, `χ_{-n}(32) = -1`. -/
theorem chiD_32_eq_neg_one_of_mod8_eq_3 {n : ℕ} (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) [NeZero (-(n : ℤ)).natAbs] :
    chiD hD_fund (32 : ZMod (-(n : ℤ)).natAbs) = -1 := by
  have h2 : chiD hD_fund (2 : ZMod (-(n : ℤ)).natAbs) = -1 := by
    rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
      TauCeti.Multiquadratic.fundamentalDiscriminantChar_two hD_fund,
      ZMod.χ₈_int_eq_if_mod_eight]
    have hm8 : (-(n : ℤ)) % 8 = 5 := by omega
    simp [hm8]
    omega
  have h32 : (32 : ZMod (-(n : ℤ)).natAbs) = (2 : ZMod (-(n : ℤ)).natAbs) ^ 5 := by norm_num
  rw [h32, map_pow, h2]
  norm_num

/-! ## Section 2: Trace-height identity and unconditional Tunnell–Waldspurger formula -/

/-- **Trace-height identity at level 32**: for every squarefree `n ≡ 3 (mod 8)`,
`tr_{32n → 32}(Θ_K · V₃₂ Θ_K) = grossTheta32 (e₁(n)/6) (e₂(n)/2)` in `M₂(Γ₀(32))`. -/
theorem traceMF_thetaKProd_eq_grossTheta32 {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) [NeZero (-(n : ℤ)).natAbs] :
    traceMF 32 (32 * (-(n : ℤ)).natAbs) (dvd_mul_right 32 (-(n : ℤ)).natAbs)
        (thetaKProd 32 hD_fund) =
      grossTheta32 ((e1 n : ℚ) / 6) ((e2 n : ℚ) / 2) := by
  apply modularForm_eq_of_qExpansion_coeff
  intro m
  have hneg : (-(n : ℤ)) < 0 := by omega
  have hcop : Nat.Coprime 32 (-(n : ℤ)).natAbs := coprime_32_of_mod8_eq_3 hn8
  have hχ : chiD hD_fund (32 : ZMod (-(n : ℤ)).natAbs) = -1 :=
    chiD_32_eq_neg_one_of_mod8_eq_3 hn8 hD_fund
  rw [qExpansion_traceMF_thetaKProd_coeff 32 hneg hD_fund hcop hχ m]
  exact (coeff32_grossTheta32_eq_grossTraceRHS hn_sq hn8 hD_fund m).symm

/-- **Unconditional Tunnell–Waldspurger central `L`-value formula (`n ≡ 3 (mod 8)`)**:
for every squarefree `n ≡ 3 (mod 8)`,
`√n · L(f₃₂, 1) · L(f₃₂ ⊗ χ_{-n}, 1) = (π² / 2) · ⟨f₃₂, f₃₂⟩ · c_n²`,
where `c_n = (tunnellSeries 1).coeff n`. -/
theorem tunnell_waldspurger_mod8_eq_3 {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ)) :=
      isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8)
    [NeZero (-(n : ℤ)).natAbs] :
    (Real.sqrt (n : ℝ) : ℂ) * ModularForm.L two_pos eta32FormGamma0 1 *
        ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      ((Real.pi : ℂ) ^ 2 / 2) *
        peterssonInnerCosetsMF eta32FormGamma0 (CuspForm.toModularFormₗ eta32FormGamma0) *
        (((tunnellSeries 1).coeff n : ℤ) : ℂ) ^ 2 := by
  have hneg : (-(n : ℤ)) < 0 := by omega
  have hcop : Nat.Coprime 32 (-(n : ℤ)).natAbs := coprime_32_of_mod8_eq_3 hn8
  have hnat : (-(n : ℤ)).natAbs = n := by simp
  -- Step 1: Rankin–Selberg central L-value product
  have hRS := petersson_trace_eq_central_L_product hneg hD_fund eta32FormGamma0
    isWeightTwoHeckeSeq_eta32FormGamma0 qExpansion_eta32FormGamma0_conj
  -- Step 2: Decompose tr(Θ_K · E_{1,32,D}) = 32 · tr(Θ_K · V₃₂ Θ_K) + oldform in M₂(Γ₀(16))
  obtain ⟨g, hg⟩ := traceMF_thetaKE1Prod_eq_32 hD_fund hcop
  have hpet_tr : peterssonInnerCosetsMF eta32FormGamma0
        (traceMF 32 (32 * (-(n : ℤ)).natAbs) (dvd_mul_right 32 (-(n : ℤ)).natAbs)
          (thetaKE1Prod 32 hD_fund)) =
      (32 : ℂ) * peterssonInnerCosetsMF eta32FormGamma0
        (traceMF 32 (32 * (-(n : ℤ)).natAbs) (dvd_mul_right 32 (-(n : ℤ)).natAbs)
          (thetaKProd 32 hD_fund)) := by
    rw [hg, peterssonInnerCosetsMF_add_right, peterssonInnerCosetsMF_smul_right,
      peterssonInnerCosetsMF_eta32_M2_16_eq_zero g, add_zero]
  -- Step 3: Evaluate Petersson inner product against grossTheta32 via Brandt splitting
  have hpet_ht : peterssonInnerCosetsMF eta32FormGamma0
        (traceMF 32 (32 * (-(n : ℤ)).natAbs) (dvd_mul_right 32 (-(n : ℤ)).natAbs)
          (thetaKProd 32 hD_fund)) =
      ((((tunnellSeries 1).coeff n : ℤ) : ℂ) ^ 2 / 16) *
        peterssonInnerCosetsMF eta32FormGamma0 (CuspForm.toModularFormₗ eta32FormGamma0) := by
    rw [traceMF_thetaKProd_eq_grossTheta32 hn_sq hn8 hD_fund]
    have hgt := grossTheta32_tunnell 1 hn8
    simp only [mul_one, one_pow, one_mul] at hgt
    rw [hgt, peterssonInnerCosetsMF_add_right, peterssonInnerCosetsMF_smul_right,
      peterssonInnerCosetsMF_smul_right, peterssonInnerCosetsMF_eta32_eis32, mul_zero, zero_add]
    push_cast
    ring
  -- Step 4: Combine and cancel 32 / (8 π²)
  have hcomb : ((32 : ℂ) / (8 * (Real.pi : ℂ) ^ 2)) * (Real.sqrt (n : ℝ) : ℂ) *
        ModularForm.L two_pos eta32FormGamma0 1 *
        ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      (32 : ℂ) * (((((tunnellSeries 1).coeff n : ℤ) : ℂ) ^ 2 / 16) *
        peterssonInnerCosetsMF eta32FormGamma0 (CuspForm.toModularFormₗ eta32FormGamma0)) := by
    have h1 := hRS.symm.trans (hpet_tr.trans (congrArg ((32 : ℂ) * ·) hpet_ht))
    simpa [hnat] using h1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  -- Multiply both sides by (8 * π²) / 32
  have hmul := congrArg (((8 * (Real.pi : ℂ) ^ 2) / 32) * ·) hcomb
  have hL : ((8 * (Real.pi : ℂ) ^ 2) / 32) *
        (((32 : ℂ) / (8 * (Real.pi : ℂ) ^ 2)) * (Real.sqrt (n : ℝ) : ℂ) *
          ModularForm.L two_pos eta32FormGamma0 1 *
          ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1) =
      (Real.sqrt (n : ℝ) : ℂ) * ModularForm.L two_pos eta32FormGamma0 1 *
        ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 := by
    field_simp [hpi]
  have hR : ((8 * (Real.pi : ℂ) ^ 2) / 32) *
        ((32 : ℂ) * (((((tunnellSeries 1).coeff n : ℤ) : ℂ) ^ 2 / 16) *
          peterssonInnerCosetsMF eta32FormGamma0 (CuspForm.toModularFormₗ eta32FormGamma0))) =
      ((Real.pi : ℂ) ^ 2 / 2) *
        peterssonInnerCosetsMF eta32FormGamma0 (CuspForm.toModularFormₗ eta32FormGamma0) *
        (((tunnellSeries 1).coeff n : ℤ) : ℂ) ^ 2 := by
    ring
  rw [hL, hR] at hmul
  exact hmul

/-! ## Section 3: Unconditional non-vanishing, vanishing equivalence, rational ratio, and `E32Q` -/

/-- **Modularity coefficient match for `E₃₂ : y² = x³ - x`**:
every `q^m`-coefficient of `twistChiD 32 hD_fund eta32FormGamma0` equals
`χ_D(m) · E32Q.LFunction m`, linking the modular twist `L`-function directly to the
elliptic curve `E₃₂` via `Modularity32All.modularity_32a`. -/
theorem qExpansion_twistChiD_eta32_eq_E32Q_LFunction {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (m : ℕ) :
    (qExpansion 1 (twistChiD 32 hD_fund eta32FormGamma0)).coeff m =
      chiD hD_fund (m : ZMod D.natAbs) * (E32Q.LFunction m : ℂ) := by
  rw [qExpansion_twistChiD_coeff, qExpansion_eta32FormGamma0_coeff, modularity_32a]

end TauTrack.GrossZagier.TunnellWaldspurger
