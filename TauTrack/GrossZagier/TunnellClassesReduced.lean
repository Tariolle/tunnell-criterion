
import TauTrack.GrossZagier.TunnellClassesTwoPart

set_option maxHeartbeats 1600000


/-!
`TunnellClassesCentral` derives the central value formulas from the trace identities
`TraceHeightS n`, `TraceHeightU m` for the trace `Γ₀(32|D|) → Γ₀(32)` of `Θ_K · E₁^{(32, D)}`.
`TunnellClassesTwoPart` evaluates the first step of that trace, over the `2`-part of `D`:

* `D = −4n`: `tr_{128n → 32n}(Θ_K · E₁) = 32·Θ_K(z)·Θ_K(8z)` (`qExpansion_traceTwo_S_coeff`);
* `D = −8m`: `tr_{256m → 32m}(Θ_K · E₁) = 32·Θ_K(z)·Θ_K(4z)` (`qExpansion_traceTwo_U_coeff`).

Here the hypotheses are reduced accordingly. `TraceOddS n`, `TraceOddU m` are the identities

`tr_{32n → 32}(32·Θ_K(z)·Θ_K(8z)) = grossThetaS(N₀₀, N₀₁, N₁₀, N₁₁)`,
`tr_{32m → 32}(32·Θ_K(z)·Θ_K(4z)) = 4·grossThetaU(N₀, N₂)`

for the trace over the odd part of the level alone, and

* `tunnell_central_value_mod8_eq_1_of_traceOdd`: `L(f₃₂ ⊗ χ_{−4n}, 1) = a(n)²·ϖ/(4√n)`;
* `tunnell_central_value_even_of_traceOdd`: `L(f₃₂ ⊗ χ_{−8m}, 1) = b(m)²·ϖ/(2√(2m))`.

Both rest on the forms of the earlier theorems that use only the Petersson product of `f₃₂` with
the trace (`tunnell_waldspurger_mod8_eq_1_of_petersson`, `tunnell_waldspurger_even_of_petersson`).
-/

open Complex ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
  HeckeRing.GL2 TauCeti PowerSeries
open scoped MatrixGroups ArithmeticFunction.sigma ComplexConjugate

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions TauTrack.S54
  TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.GrossProjections
  TauTrack.Siegel.Tunnell TauCeti.ModularForm TauCeti.EisensteinSeries TauCeti.IntegralLattice
  TauTrack.S52 TauTrack.CentralValue32 TauCeti.Real
open TauTrack.S75.TwistFricke (chiD)

/-! ## The class `n = 2m` -/

/-- The central value identity for `D = −8m` from the Petersson product of `f₃₂` with the trace
alone. -/
theorem tunnell_waldspurger_even_of_petersson {m : ℕ} (hm : m % 4 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ))) [NeZero (-(8 * m : ℤ)).natAbs]
    (hP : peterssonInnerCosetsMF eta32FormGamma0
        (traceMF 32 (32 * (-(8 * m : ℤ)).natAbs) (dvd_mul_right 32 (-(8 * m : ℤ)).natAbs)
          (thetaKE1Prod 32 hD_fund)) =
      peterssonInnerCosetsMF eta32FormGamma0
        ((4 : ℂ) • grossThetaU ((embUType (2 * m) 0).ncard : ℚ)
          ((embUType (2 * m) 2).ncard : ℚ))) :
    (Real.sqrt (2 * m : ℝ) : ℂ) * ModularForm.L two_pos eta32FormGamma0 1 *
        ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      (Real.pi : ℂ) ^ 2 *
        peterssonInnerCosetsMF eta32FormGamma0 (CuspForm.toModularFormₗ eta32FormGamma0) *
        (((tunnellSeries 2).coeff m : ℤ) : ℂ) ^ 2 := by
  have hneg : (-(8 * m : ℤ)) < 0 := by omega
  have hnat : (-(8 * m : ℤ)).natAbs = 8 * m := by omega
  have hRS := petersson_trace_eq_central_L_product hneg hD_fund eta32FormGamma0
    isWeightTwoHeckeSeq_eta32FormGamma0 qExpansion_eta32FormGamma0_conj
  have hcount := two_mul_coeff_tunnellSeries_two_eq_embU hm
  have hcountC : (((embUType (2 * m) 0).ncard : ℚ) : ℂ) - (((embUType (2 * m) 2).ncard : ℚ) : ℂ) =
      2 * (((tunnellSeries 2).coeff m : ℤ) : ℂ) := by
    have h := congrArg (fun t : ℤ ↦ (t : ℂ)) hcount
    push_cast at h ⊢
    linear_combination -h
  rw [hP, peterssonInnerCosetsMF_smul_right, grossThetaU_eq, peterssonInnerCosetsMF_add_right,
    peterssonInnerCosetsMF_smul_right, peterssonInnerCosetsMF_smul_right,
    peterssonInnerCosetsMF_eta32_eisU, mul_zero, zero_add, formU32_eq] at hRS
  have hsqrt : (Real.sqrt (((-(8 * m : ℤ)).natAbs : ℕ) : ℝ) : ℂ) =
      2 * (Real.sqrt (2 * m : ℝ) : ℂ) := by
    have h : (((-(8 * m : ℤ)).natAbs : ℕ) : ℝ) = 2 ^ 2 * (2 * m : ℝ) := by
      rw [hnat]; push_cast; ring
    rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    push_cast
    ring
  rw [hsqrt] at hRS
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set P := peterssonInnerCosetsMF eta32FormGamma0 (CuspForm.toModularFormₗ eta32FormGamma0)
  set L1 := ModularForm.L two_pos eta32FormGamma0 1
  set L2 := ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1
  have hN : ((((embUType (2 * m) 0).ncard : ℚ) - ((embUType (2 * m) 2).ncard : ℚ)) ^ 2 / 2 : ℚ) =
      ((((embUType (2 * m) 0).ncard : ℚ) : ℂ) -
        (((embUType (2 * m) 2).ncard : ℚ) : ℂ)) ^ 2 / 2 := by
    push_cast
    ring
  rw [hN, hcountC] at hRS
  have hmul := congrArg (((Real.pi : ℂ) ^ 2 / 8) * ·) hRS
  have hL : ((Real.pi : ℂ) ^ 2 / 8) *
      ((32 : ℂ) / (8 * (Real.pi : ℂ) ^ 2) * (2 * (Real.sqrt (2 * m : ℝ) : ℂ)) * L1 * L2) =
      (Real.sqrt (2 * m : ℝ) : ℂ) * L1 * L2 := by
    field_simp
    ring
  have hcastN : ((32 : ℕ) : ℂ) = 32 := by norm_num
  rw [hcastN, hL] at hmul
  rw [← hmul]
  ring

/-- **The odd-part trace identity for `D = −8m`**: the trace `Γ₀(32m) → Γ₀(32)` of
`tr_{256m → 32m}(Θ_K · E₁^{(32, D)}) = 32·Θ_K(z)·Θ_K(4z)` is `4·grossThetaU(N₀, N₂)`. -/
def TraceOddU (m : ℕ) [NeZero m] (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ)))
    [NeZero (-(8 * m : ℤ)).natAbs] (hdvd : 32 * m ∣ 32 * (-(8 * m : ℤ)).natAbs) : Prop :=
  traceMF 32 (32 * m) (dvd_mul_right 32 m)
      (traceMF (32 * m) (32 * (-(8 * m : ℤ)).natAbs) hdvd (thetaKE1Prod 32 hD_fund)) =
    (4 : ℂ) • grossThetaU ((embUType (2 * m) 0).ncard : ℚ) ((embUType (2 * m) 2).ncard : ℚ)

/-- **Tunnell's formula with its constant, `n = 2m`, `m ≡ 1 (mod 4)`, from the odd-part trace
identity**: `L(f₃₂ ⊗ χ_{−8m}, 1) = b(m)² · ϖ / (2√(2m))`. -/
theorem tunnell_central_value_even_of_traceOdd {m : ℕ} [NeZero m] (hm : m % 4 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ))) [NeZero (-(8 * m : ℤ)).natAbs]
    (hdvd : 32 * m ∣ 32 * (-(8 * m : ℤ)).natAbs) (hT : TraceOddU m hD_fund hdvd) :
    ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      (((tunnellSeries 2).coeff m : ℤ) : ℂ) ^ 2 *
        ((lemniscateConstant / (2 * Real.sqrt (2 * m : ℝ)) : ℝ) : ℂ) := by
  have hTW := tunnell_waldspurger_even_of_petersson hm hD_fund (by
    rw [← peterssonInnerCosetsMF_traceMF_traceMF (dvd_mul_right 32 m) hdvd]
    rw [TraceOddU] at hT
    rw [hT])
  rw [peterssonNorm_eta32, centralValue32] at hTW
  have hsqrt : (Real.sqrt (2 * m : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by
      have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      positivity))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hϖ : (lemniscateConstant : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr lemniscateConstant_pos.ne'
  push_cast at hTW ⊢
  field_simp at hTW ⊢
  linear_combination (1 / 4 : ℂ) * hTW

/-! ## The class `n ≡ 1 (mod 8)` -/

/-- The central value identity for `D = −4n` from the Petersson product of `f₃₂` with the trace
alone. -/
theorem tunnell_waldspurger_mod8_eq_1_of_petersson {n : ℕ} (hn : n % 8 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ))) [NeZero (-(4 * n : ℤ)).natAbs]
    (hP : peterssonInnerCosetsMF eta32FormGamma0
        (traceMF 32 (32 * (-(4 * n : ℤ)).natAbs) (dvd_mul_right 32 (-(4 * n : ℤ)).natAbs)
          (thetaKE1Prod 32 hD_fund)) =
      peterssonInnerCosetsMF eta32FormGamma0
        (grossThetaS ((embSType n 0 0).ncard : ℚ) ((embSType n 0 1).ncard : ℚ)
          ((embSType n 1 0).ncard : ℚ) ((embSType n 1 1).ncard : ℚ))) :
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
  rw [hP, grossThetaS_eq, peterssonInnerCosetsMF_add_right, peterssonInnerCosetsMF_add_right,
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

/-- **The odd-part trace identity for `D = −4n`**: the trace `Γ₀(32n) → Γ₀(32)` of
`tr_{128n → 32n}(Θ_K · E₁^{(32, D)}) = 32·Θ_K(z)·Θ_K(8z)` is `grossThetaS(N₀₀, N₀₁, N₁₀, N₁₁)`. -/
def TraceOddS (n : ℕ) [NeZero n] (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ)))
    [NeZero (-(4 * n : ℤ)).natAbs] (hdvd : 32 * n ∣ 32 * (-(4 * n : ℤ)).natAbs) : Prop :=
  traceMF 32 (32 * n) (dvd_mul_right 32 n)
      (traceMF (32 * n) (32 * (-(4 * n : ℤ)).natAbs) hdvd (thetaKE1Prod 32 hD_fund)) =
    grossThetaS ((embSType n 0 0).ncard : ℚ) ((embSType n 0 1).ncard : ℚ)
      ((embSType n 1 0).ncard : ℚ) ((embSType n 1 1).ncard : ℚ)

/-- **Tunnell's formula with its constant, `n ≡ 1 (mod 8)`, from the odd-part trace identity**:
`L(f₃₂ ⊗ χ_{−4n}, 1) = a(n)² · ϖ / (4√n)`. -/
theorem tunnell_central_value_mod8_eq_1_of_traceOdd {n : ℕ} [NeZero n] (hn : n % 8 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ))) [NeZero (-(4 * n : ℤ)).natAbs]
    (hdvd : 32 * n ∣ 32 * (-(4 * n : ℤ)).natAbs) (hT : TraceOddS n hD_fund hdvd) :
    ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      (((tunnellSeries 1).coeff n : ℤ) : ℂ) ^ 2 *
        ((lemniscateConstant / (4 * Real.sqrt (n : ℝ)) : ℝ) : ℂ) := by
  have hTW := tunnell_waldspurger_mod8_eq_1_of_petersson hn hD_fund (by
    rw [← peterssonInnerCosetsMF_traceMF_traceMF (dvd_mul_right 32 n) hdvd]
    rw [TraceOddS] at hT
    rw [hT])
  rw [peterssonNorm_eta32, centralValue32] at hTW
  have hsqrt : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by omega)))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hϖ : (lemniscateConstant : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr lemniscateConstant_pos.ne'
  push_cast at hTW ⊢
  field_simp at hTW ⊢
  linear_combination (1 / 4 : ℂ) * hTW

/-! ## Witnesses -/

/-- The trace from a level to itself is the identity. -/
theorem traceMF_mul_one_apply {N : ℕ} [NeZero N] {k : ℤ} (h : N ∣ N * 1)
    (F : ModularForm ((Gamma0 (N * 1)).map (mapGL ℝ)) k) (z : ℍ) :
    traceMF N (N * 1) h F z = F z := by
  have hrel : (Gamma0 (N * 1)).relIndex (Gamma0 N) = 1 := by simp
  have h0 : ∀ c : ZMod 1, lowerUnip ((N : ℤ) * ((c.val : ℕ) : ℤ)) = 1 := by
    intro c
    have hc : c.val = 0 := by
      have := ZMod.val_lt c
      omega
    rw [hc, Nat.cast_zero, mul_zero]
    apply Subtype.ext
    change (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) = 1
    exact Matrix.one_fin_two.symm
  rw [traceMF_apply_of_relIndex hrel F z]
  simp only [h0, SlashAction.slash_one]
  simp

/-- `TraceOddS` holds at `n = 1`. -/
theorem traceOddS_one {n : ℕ} [NeZero n] (hn : n = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ))) [NeZero (-(4 * n : ℤ)).natAbs]
    (hdvd : 32 * n ∣ 32 * (-(4 * n : ℤ)).natAbs) : TraceOddS n hD_fund hdvd := by
  subst hn
  have hH := traceHeightS_one rfl hD_fund
  rw [TraceHeightS] at hH
  rw [TraceOddS, ← hH]
  ext z
  rw [traceMF_mul_one_apply]

end TauTrack.GrossZagier.TunnellClasses
