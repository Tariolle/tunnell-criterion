
import TauTrack.GrossZagier.TunnellClassesOddTrace

set_option maxHeartbeats 1600000


/-!
For `D = −4n` (`n ≡ 1 (mod 4)` squarefree) and `D = −8m` (`m ≡ 1 (mod 4)` squarefree) the trace
of `Θ_K · E₁^{(32, D)}` from `Γ₀(32|D|)` to `Γ₀(32)` is taken in two steps
(`TunnellClassesReduced`): the `2`-part of the level gives `32·Θ_K(z)·Θ_K(N'z)`, `N' = 8` resp.
`4` (`TunnellClassesTwoPart`), and the odd part is `TunnellClassesOddTrace.qExpansion_traceMF_odd_coeff`
with `D = D₂·D_o`, `D₂ = −4` resp. `−8` and `D_o = n` resp. `m`.

* `genusSumS n m`, `genusSumU m' m`: formula (F) of `docs/TUNNELL-CLASSES-1-2.md` for the two
  classes, the interface between the trace side and the coefficient side.
* `qExpansion_traceOddS_coeff`, `qExpansion_traceOddU_coeff` (**piece (A)**, unconditional): the
  Fourier coefficients of the trace are `32·genusSumS n m`, resp. `32·genusSumU m' m`.
* `GenusCountS n`, `GenusCountU m`: the nine identities between the embedding numbers by type
  and formula (F) (**piece (B)**), statements of arithmetic only.
* `traceOddS_iff_genusCountS`, `traceOddU_iff_genusCountU`: the trace identities are equivalent
  to them.
* `genusCountS_one`, `genusCountU_one`: witnesses.
* `tunnell_central_value_mod8_eq_1_of_genusCountS`, `tunnell_central_value_even_of_genusCountU`:
  Tunnell's formula from (B).
-/

open Complex ModularForm UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossTraceAllD
open TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.CentralValue32
open scoped MatrixGroups

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier.TunnellQuaternions TauTrack.GrossZagier.GrossProjections
  TauTrack.Siegel.Tunnell TauTrack.S52 TauCeti.Real

/-! ## The `2`-part of the trace, pointwise -/

section Pointwise

variable {D : ℤ} [NeZero D.natAbs]

/-- `Σ_{c mod q₂} Θ_K ∣ [1, 0; q₁c, 1] (w) = Θ_K(w/q₂)` for `|D| = q₁q₂`, also for `q₁ = 1`. -/
theorem hasSum_sum_thetaK_slash_lowerUnip_mul_of_pos {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (hD_neg : D < 0) (hD : Int.IsFundamentalDiscr D) (hq : D.natAbs = q₁ * q₂) (w : ℍ) :
    HasSum
      (fun m : ℕ ↦ (qExpansion 1 (thetaK hD)).coeff m *
        Function.Periodic.qParam (q₂ : ℝ) (w : ℂ) ^ m)
      (∑ c : ZMod q₂,
        ((⇑(thetaK hD) : ℍ → ℂ) ∣[(1 : ℤ)] lowerUnip ((q₁ * c.val : ℕ) : ℤ)) w) := by
  rcases Nat.lt_or_ge 1 q₁ with h1 | h1
  · exact hasSum_sum_thetaK_slash_lowerUnip_mul hD_neg hD hq h1 w
  · have hq1 : q₁ = 1 := le_antisymm h1 (NeZero.pos q₁)
    subst hq1
    have hq2 : q₂ = D.natAbs := by omega
    subst hq2
    simp only [one_mul]
    exact hasSum_sum_thetaK_slash_lowerUnip hD_neg hD w

/-- **The trace over the part of `D` dividing the level, pointwise**: for `|D| = q₁q₂` and
`N = e·q₂`, the trace `Γ₀(N|D|) → Γ₀(N q₁)` of `Θ_K · E₁^{(N, D)}` is `N·Θ_K(z)·Θ_K(e z)`. -/
theorem traceMF_thetaKE1Prod_apply_eq_thetaKProd {N e q₁ q₂ : ℕ} [NeZero N] [NeZero e]
    [NeZero q₁] [NeZero q₂] (hD_neg : D < 0) (hD : Int.IsFundamentalDiscr D)
    (hq : D.natAbs = q₁ * q₂) (hNe : N = e * q₂)
    (hrad : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ D.natAbs) (hdvd : N * q₁ ∣ N * D.natAbs)
    (hrel : (Gamma0 (N * D.natAbs)).relIndex (Gamma0 (N * q₁)) = q₂) (z : ℍ) :
    (traceMF (N * q₁) (N * D.natAbs) hdvd (thetaKE1Prod N hD)) z =
      (N : ℂ) * thetaKProd e hD z := by
  rw [traceMF_thetaKE1Prod_apply_mul hD hq (Dvd.intro_left e hNe.symm) hrad hdvd hrel z,
    coe_thetaKProd]
  congr 2
  have h2 := hasSum_sum_thetaK_slash_lowerUnip_mul_of_pos hD_neg hD hq (TauCeti.scaleGL N • z)
  rw [qParam_scaleGL_eq_pow_of_eq hNe z] at h2
  have h3 := ModularForm.hasSum_qExpansion (f := thetaK hD) one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map D.natAbs) (TauCeti.scaleGL e • z)
  rw [TunnellClasses.qParam_scaleGL_eq_pow (h := 1)] at h3
  exact h2.unique h3

end Pointwise

/-! ## Splittings -/

section Split

theorem chiD_intCast_eq_kroneckerSym {E : ℤ} [NeZero E.natAbs] (hE : Int.IsFundamentalDiscr E)
    (x : ℤ) : chiD hE (x : ZMod E.natAbs) = ((TauCeti.kroneckerSym E x : ℤ) : ℂ) := by
  rw [chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
    TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast]

/-- A product `D = D₂·D_o < 0` of coprime fundamental discriminants with `|D₂| > 1` is a
splitting in the sense of `OddSplit`. -/
theorem oddSplit_of_eq_mul {D D₂ Do : ℤ} [NeZero D.natAbs] [NeZero D₂.natAbs]
    [NeZero Do.natAbs] (hD : Int.IsFundamentalDiscr D) (hD₂ : Int.IsFundamentalDiscr D₂)
    (hDo : Int.IsFundamentalDiscr Do) (hneg : D < 0) (hmul : D = D₂ * Do)
    (hcop : Nat.Coprime D₂.natAbs Do.natAbs) (h1 : 1 < D₂.natAbs) : OddSplit hD hD₂ hDo where
  neg := hneg
  natAbs_eq := by rw [hmul, Int.natAbs_mul]
  coprime := hcop
  one_lt := h1
  chi_eq := fun x ↦ by
    rw [chiD_intCast_eq_kroneckerSym, chiD_intCast_eq_kroneckerSym,
      chiD_intCast_eq_kroneckerSym, ← Int.cast_mul]
    congr 1
    rw [hmul]
    exact TauCeti.kroneckerSym_mul_left (Int.natAbs_ne_zero.mp (NeZero.ne D₂.natAbs))
      (Int.natAbs_ne_zero.mp (NeZero.ne Do.natAbs)) x

instance neZero_natAbs_natCast {n : ℕ} [NeZero n] : NeZero (n : ℤ).natAbs :=
  ⟨by rw [Int.natAbs_natCast]; exact NeZero.ne n⟩

/-- For `−4n` fundamental and `n ≡ 1 (mod 4)`, `n` is a fundamental discriminant. -/
theorem isFundamentalDiscr_natCast_of_neg_four_mul {n : ℕ} (hn : n % 4 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ))) : Int.IsFundamentalDiscr (n : ℤ) := by
  rw [Int.isFundamentalDiscr_iff_squarefree] at hD_fund ⊢
  refine Or.inl ⟨by omega, ?_⟩
  rcases hD_fund with ⟨h1, -⟩ | ⟨-, hsq, -⟩
  · omega
  · have h4 : (-(4 * n : ℤ)) / 4 = -(n : ℤ) := by omega
    rw [h4, ← Int.squarefree_natAbs] at hsq
    rw [← Int.squarefree_natAbs]
    simpa using hsq

/-- For `−8m` fundamental and `m ≡ 1 (mod 4)`, `m` is a fundamental discriminant. -/
theorem isFundamentalDiscr_natCast_of_neg_eight_mul {m : ℕ} (hm : m % 4 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ))) : Int.IsFundamentalDiscr (m : ℤ) := by
  rw [Int.isFundamentalDiscr_iff_squarefree] at hD_fund ⊢
  refine Or.inl ⟨by omega, ?_⟩
  rcases hD_fund with ⟨h1, -⟩ | ⟨-, hsq, -⟩
  · omega
  · have h4 : (-(8 * m : ℤ)) / 4 = -((2 * m : ℕ) : ℤ) := by push_cast; omega
    rw [h4, ← Int.squarefree_natAbs, Int.natAbs_neg, Int.natAbs_natCast] at hsq
    rw [← Int.squarefree_natAbs, Int.natAbs_natCast]
    exact hsq.of_mul_right

end Split

/-! ## The class `n ≡ 1 (mod 8)`: `D = −4n` -/

section ClassS

variable {n : ℕ} [NeZero n]

/-- **Formula (F) for `D = −4n`**: `c₀·r_K(m) + [8 ∣ m]·c₀·r_K(m/8)` plus the sum over
`n₁ + 8n₂ = mn` and over the splittings `n = D₁·D₂'` into fundamental discriminants with every
prime of `D₁` dividing `n₁`, of `χ_{D₁}(−8)·r(n₁)·r(n₂)`,
`r(k) = Σ_{d ∣ k} χ_{D₁}(d)·χ_{D₂'}(k/d)·χ_{−4}(k/d)`; `c₀²` for `m = 0`. Here `c₀ = −B_{1,χ_D}/2`
(`thetaKConstTerm`) and `χ_{−4}` is `CentralValue32.chi4Int`. -/
noncomputable def genusSumS (n : ℕ) [NeZero n] (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ)))
    [NeZero (-(4 * n : ℤ)).natAbs] (hDo : Int.IsFundamentalDiscr (n : ℤ)) (m : ℕ) : ℂ :=
  oddTraceRHS 8 hD_fund hDo (fun k ↦ (chi4Int k : ℂ)) m

theorem oddSplitS (hn : n % 4 = 1) (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ)))
    [NeZero (-(4 * n : ℤ)).natAbs] (hDo : Int.IsFundamentalDiscr (n : ℤ)) :
    OddSplit hD_fund isFundamentalDiscr_neg_four hDo := by
  refine oddSplit_of_eq_mul _ _ _ (by have := NeZero.pos n; omega) (by ring) ?_ (by decide)
  rw [Int.natAbs_natCast]
  exact (Nat.Coprime.pow_left 2 ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)) :
    Nat.Coprime (2 ^ 2) n)

/-- **Piece (A) for `D = −4n`**: the Fourier coefficients of the trace of
`Θ_K · E₁^{(32, D)}` to `Γ₀(32)`, taken in two steps, are `32` times formula (F). -/
theorem qExpansion_traceOddS_coeff (hn : n % 4 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ))) [NeZero (-(4 * n : ℤ)).natAbs]
    (hdvd : 32 * n ∣ 32 * (-(4 * n : ℤ)).natAbs) (hDo : Int.IsFundamentalDiscr (n : ℤ))
    (m : ℕ) :
    (qExpansion 1 (traceMF 32 (32 * n) (dvd_mul_right 32 n)
      (traceMF (32 * n) (32 * (-(4 * n : ℤ)).natAbs) hdvd (thetaKE1Prod 32 hD_fund)))).coeff m =
      32 * genusSumS n hD_fund hDo m := by
  have hsplit := oddSplitS hn hD_fund hDo
  have hq : (-(4 * n : ℤ)).natAbs = n * 4 := by omega
  have hrel : (Gamma0 (32 * (-(4 * n : ℤ)).natAbs)).relIndex (Gamma0 (32 * n)) = 4 := by
    have h := relIndex_Gamma0_two_pow_mul (n := n) (a := 5) (b := 7) (by omega) (by norm_num)
      (by norm_num)
    have e1 : 32 * (-(4 * n : ℤ)).natAbs = 2 ^ 7 * n := by rw [hq]; ring
    have e2 : 32 * n = 2 ^ 5 * n := by norm_num
    rw [e1, e2]
    exact h
  have hT : ∀ z : ℍ,
      (traceMF (32 * n) (32 * (-(4 * n : ℤ)).natAbs) hdvd (thetaKE1Prod 32 hD_fund)) z =
        ((32 : ℕ) : ℂ) * thetaKProd 8 hD_fund z := fun z ↦
    traceMF_thetaKE1Prod_apply_eq_thetaKProd (N := 32) (e := 8) (q₁ := n) (q₂ := 4)
      hsplit.neg hD_fund hq (by norm_num)
      (fun p hp h ↦ by rw [prime_dvd_32 hp h, hq]; exact ⟨n * 2, by ring⟩) hdvd hrel z
  have hcop8 : Nat.Coprime 8 (n : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    exact (Nat.Coprime.pow_left 3 ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)) :
      Nat.Coprime (2 ^ 3) n)
  have hcop32 : Nat.Coprime 32 (n : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    exact (Nat.Coprime.pow_left 5 ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)) :
      Nat.Coprime (2 ^ 5) n)
  have h := qExpansion_traceMF_odd_coeff hsplit 8 hcop8 (L := 32) (by decide) hcop32
    (T := traceMF (32 * n) (32 * (-(4 * n : ℤ)).natAbs) hdvd (thetaKE1Prod 32 hD_fund))
    ((32 : ℕ) : ℂ) hT m
  rw [genusSumS, ← funext chiD_neg_four_natCast]
  exact_mod_cast h

/-- **Piece (B) for `D = −4n`**: the nine identities between the embedding numbers of
`ℤ[√−n]` into the order `S = ℤ[i] + 4𝒪_H` by type at `2` and formula (F). -/
def GenusCountS (n : ℕ) [NeZero n] (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ)))
    [NeZero (-(4 * n : ℤ)).natAbs] (hDo : Int.IsFundamentalDiscr (n : ℤ)) : Prop :=
  ∀ m < 9,
    (sturmS ((embSType n 0 0).ncard : ℚ) ((embSType n 0 1).ncard : ℚ)
      ((embSType n 1 0).ncard : ℚ) ((embSType n 1 1).ncard : ℚ) m : ℂ) =
    32 * genusSumS n hD_fund hDo m

/-- The trace identity `TraceOddS n` is equivalent to the arithmetic identities
`GenusCountS n`. -/
theorem traceOddS_iff_genusCountS (hn : n % 4 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ))) [NeZero (-(4 * n : ℤ)).natAbs]
    (hdvd : 32 * n ∣ 32 * (-(4 * n : ℤ)).natAbs) (hDo : Int.IsFundamentalDiscr (n : ℤ)) :
    TraceOddS n hD_fund hdvd ↔ GenusCountS n hD_fund hDo := by
  constructor
  · intro h m hm
    rw [← qExpansion_traceOddS_coeff hn hD_fund hdvd hDo m]
    rw [TraceOddS] at h
    rw [h]
    exact (coeff32_grossThetaS _ _ _ _ m hm).symm
  · intro h
    rw [TraceOddS, ← sub_eq_zero]
    apply modForm32_eq_zero_of_coeff
    intro i hi
    rw [map_sub, coeff32_grossThetaS _ _ _ _ i hi, sub_eq_zero]
    exact (qExpansion_traceOddS_coeff hn hD_fund hdvd hDo i).trans (h i hi).symm

/-- **Witness**: the identities `GenusCountS` hold at `n = 1`. -/
theorem genusCountS_one (hn : n = 1) (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ)))
    [NeZero (-(4 * n : ℤ)).natAbs] (hDo : Int.IsFundamentalDiscr (n : ℤ)) :
    GenusCountS n hD_fund hDo :=
  (traceOddS_iff_genusCountS (by omega) hD_fund ⟨4, by omega⟩ hDo).mp
    (traceOddS_one hn hD_fund _)

/-- **Tunnell's formula for `n ≡ 1 (mod 8)` from the arithmetic identities (B)**:
`L(f₃₂ ⊗ χ_{−4n}, 1) = a(n)²·ϖ/(4√n)`. -/
theorem tunnell_central_value_mod8_eq_1_of_genusCountS (hn : n % 8 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ))) [NeZero (-(4 * n : ℤ)).natAbs]
    (hB : GenusCountS n hD_fund (isFundamentalDiscr_natCast_of_neg_four_mul (by omega) hD_fund)) :
    ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      (((tunnellSeries 1).coeff n : ℤ) : ℂ) ^ 2 *
        ((lemniscateConstant / (4 * Real.sqrt (n : ℝ)) : ℝ) : ℂ) :=
  tunnell_central_value_mod8_eq_1_of_traceOdd hn hD_fund ⟨4, by omega⟩
    ((traceOddS_iff_genusCountS (by omega) hD_fund ⟨4, by omega⟩ _).mpr hB)

end ClassS

/-! ## The class `n = 2m`: `D = −8m` -/

section ClassU

variable {m : ℕ} [NeZero m]

/-- **Formula (F) for `D = −8m`**: `c₀·r_K(k) + [4 ∣ k]·c₀·r_K(k/4)` plus the sum over
`n₁ + 4n₂ = km` and over the splittings `m = D₁·D₂'` into fundamental discriminants with every
prime of `D₁` dividing `n₁`, of `χ_{D₁}(−4)·r(n₁)·r(n₂)`,
`r(j) = Σ_{d ∣ j} χ_{D₁}(d)·χ_{D₂'}(j/d)·χ_{−8}(j/d)`; `c₀²` for `k = 0`. Here `c₀ = −B_{1,χ_D}/2`
(`thetaKConstTerm`) and `χ_{−8}` is `CentralValue32.chi8Int`. -/
noncomputable def genusSumU (m : ℕ) [NeZero m] (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ)))
    [NeZero (-(8 * m : ℤ)).natAbs] (hDo : Int.IsFundamentalDiscr (m : ℤ)) (k : ℕ) : ℂ :=
  oddTraceRHS 4 hD_fund hDo (fun j ↦ (chi8Int j : ℂ)) k

theorem oddSplitU (hm : m % 4 = 1) (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ)))
    [NeZero (-(8 * m : ℤ)).natAbs] (hDo : Int.IsFundamentalDiscr (m : ℤ)) :
    OddSplit hD_fund isFundamentalDiscr_neg_eight hDo := by
  refine oddSplit_of_eq_mul _ _ _ (by have := NeZero.pos m; omega) (by ring) ?_ (by decide)
  rw [Int.natAbs_natCast]
  exact (Nat.Coprime.pow_left 3 ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)) :
    Nat.Coprime (2 ^ 3) m)

/-- **Piece (A) for `D = −8m`**: the Fourier coefficients of the trace of
`Θ_K · E₁^{(32, D)}` to `Γ₀(32)`, taken in two steps, are `32` times formula (F). -/
theorem qExpansion_traceOddU_coeff (hm : m % 4 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ))) [NeZero (-(8 * m : ℤ)).natAbs]
    (hdvd : 32 * m ∣ 32 * (-(8 * m : ℤ)).natAbs) (hDo : Int.IsFundamentalDiscr (m : ℤ))
    (k : ℕ) :
    (qExpansion 1 (traceMF 32 (32 * m) (dvd_mul_right 32 m)
      (traceMF (32 * m) (32 * (-(8 * m : ℤ)).natAbs) hdvd (thetaKE1Prod 32 hD_fund)))).coeff k =
      32 * genusSumU m hD_fund hDo k := by
  have hsplit := oddSplitU hm hD_fund hDo
  have hq : (-(8 * m : ℤ)).natAbs = m * 8 := by omega
  have hrel : (Gamma0 (32 * (-(8 * m : ℤ)).natAbs)).relIndex (Gamma0 (32 * m)) = 8 := by
    have h := relIndex_Gamma0_two_pow_mul (n := m) (a := 5) (b := 8) (by omega) (by norm_num)
      (by norm_num)
    have e1 : 32 * (-(8 * m : ℤ)).natAbs = 2 ^ 8 * m := by rw [hq]; ring
    have e2 : 32 * m = 2 ^ 5 * m := by norm_num
    rw [e1, e2]
    exact h
  have hT : ∀ z : ℍ,
      (traceMF (32 * m) (32 * (-(8 * m : ℤ)).natAbs) hdvd (thetaKE1Prod 32 hD_fund)) z =
        ((32 : ℕ) : ℂ) * thetaKProd 4 hD_fund z := fun z ↦
    traceMF_thetaKE1Prod_apply_eq_thetaKProd (N := 32) (e := 4) (q₁ := m) (q₂ := 8)
      hsplit.neg hD_fund hq (by norm_num)
      (fun p hp h ↦ by rw [prime_dvd_32 hp h, hq]; exact ⟨m * 4, by ring⟩) hdvd hrel z
  have hcop4 : Nat.Coprime 4 (m : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    exact (Nat.Coprime.pow_left 2 ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)) :
      Nat.Coprime (2 ^ 2) m)
  have hcop32 : Nat.Coprime 32 (m : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    exact (Nat.Coprime.pow_left 5 ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)) :
      Nat.Coprime (2 ^ 5) m)
  have h := qExpansion_traceMF_odd_coeff hsplit 4 hcop4 (L := 32) (by decide) hcop32
    (T := traceMF (32 * m) (32 * (-(8 * m : ℤ)).natAbs) hdvd (thetaKE1Prod 32 hD_fund))
    ((32 : ℕ) : ℂ) hT k
  rw [genusSumU, ← funext chiD_neg_eight_natCast]
  exact_mod_cast h

/-- **Piece (B) for `D = −8m`**: the nine identities between the embedding numbers of
`ℤ[√−2m]` into the order `U = ℤ[i + j] + 4𝒪_H` by type at `2` and formula (F). -/
def GenusCountU (m : ℕ) [NeZero m] (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ)))
    [NeZero (-(8 * m : ℤ)).natAbs] (hDo : Int.IsFundamentalDiscr (m : ℤ)) : Prop :=
  ∀ k < 9,
    (sturmU ((embUType (2 * m) 0).ncard : ℚ) ((embUType (2 * m) 2).ncard : ℚ) k : ℂ) =
    32 * genusSumU m hD_fund hDo k

/-- The trace identity `TraceOddU m` is equivalent to the arithmetic identities
`GenusCountU m`. -/
theorem traceOddU_iff_genusCountU (hm : m % 4 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ))) [NeZero (-(8 * m : ℤ)).natAbs]
    (hdvd : 32 * m ∣ 32 * (-(8 * m : ℤ)).natAbs) (hDo : Int.IsFundamentalDiscr (m : ℤ)) :
    TraceOddU m hD_fund hdvd ↔ GenusCountU m hD_fund hDo := by
  constructor
  · intro h k hk
    rw [← qExpansion_traceOddU_coeff hm hD_fund hdvd hDo k]
    rw [TraceOddU] at h
    rw [h]
    exact (coeff32_four_smul_grossThetaU _ _ k hk).symm
  · intro h
    rw [TraceOddU, ← sub_eq_zero]
    apply modForm32_eq_zero_of_coeff
    intro i hi
    rw [map_sub, coeff32_four_smul_grossThetaU _ _ i hi, sub_eq_zero]
    exact (qExpansion_traceOddU_coeff hm hD_fund hdvd hDo i).trans (h i hi).symm

/-- **Tunnell's formula for `n = 2m`, `m ≡ 1 (mod 4)`, from the arithmetic identities (B)**:
`L(f₃₂ ⊗ χ_{−8m}, 1) = b(m)²·ϖ/(2√(2m))`. -/
theorem tunnell_central_value_even_of_genusCountU (hm : m % 4 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ))) [NeZero (-(8 * m : ℤ)).natAbs]
    (hB : GenusCountU m hD_fund (isFundamentalDiscr_natCast_of_neg_eight_mul hm hD_fund)) :
    ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      (((tunnellSeries 2).coeff m : ℤ) : ℂ) ^ 2 *
        ((lemniscateConstant / (2 * Real.sqrt (2 * m : ℝ)) : ℝ) : ℂ) :=
  tunnell_central_value_even_of_traceOdd hm hD_fund ⟨8, by omega⟩
    ((traceOddU_iff_genusCountU hm hD_fund ⟨8, by omega⟩ _).mpr hB)

end ClassU

end TauTrack.GrossZagier.TunnellClasses
