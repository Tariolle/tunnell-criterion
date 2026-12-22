
import TauTrack.GrossZagier.TunnellClassesHurwitzBoundary
import TauTrack.GrossZagier.TunnellClassesHurwitzHom

set_option maxHeartbeats 1600000


/-!
`fineBoundary` (`TunnellClassesHurwitzBoundary.lean`) proves `FineBoundary N` for every `N > 1`
with `N ≡ 1, 2 (mod 4)` and `−4N` fundamental. Here it is fed into the reductions of
`TunnellClassesHurwitzReduce.lean`: the genus counts `GenusCountS`, `GenusCountU` and Tunnell's
central-value formulas for the classes `n ≡ 1 (mod 8)` and `n = 2m`, `m ≡ 1 (mod 4)`, now depend
only on the interior counts `FineInteriorS`, `FineInteriorU`.
-/

open Quaternion

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions
  TauTrack.S73.HurwitzEmbeddings TauTrack.S73.HurwitzClassOne
  TauTrack.GrossZagier.GrossHeightTunnell TauTrack.GrossZagier.RankinSelbergOne
  TauTrack.GrossZagier.GrossTraceLocal TauTrack.GrossZagier.GrossGenus TauTrack.CentralValue32
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.Siegel.Tunnell (tunnellSeries)
open TauCeti.Real (lemniscateConstant)

section ClassS

variable {n : ℕ} [NeZero n]

/-- **`GenusCountS` from the interior count alone.** -/
theorem genusCountS_of_fineInteriorS (hn : n % 8 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ))) [NeZero (-(4 * n : ℤ)).natAbs]
    (hDo : Int.IsFundamentalDiscr (n : ℤ)) (hI : FineInteriorS n hDo) :
    GenusCountS n hD_fund hDo := by
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  · exact genusCountS_of_fine hn hD_fund hDo
      (fineBoundary hn1 (Or.inl (by omega)) rfl hD_fund) hI
  · exact genusCountS_one (by have := NeZero.pos n; omega) hD_fund hDo

/-- **Tunnell's formula for `n ≡ 1 (mod 8)` from the interior count alone**:
`L(f₃₂ ⊗ χ_{−4n}, 1) = a(n)²·ϖ/(4√n)`. -/
theorem tunnell_central_value_mod8_eq_1_of_fineInteriorS (hn : n % 8 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ))) [NeZero (-(4 * n : ℤ)).natAbs]
    (hI : FineInteriorS n (isFundamentalDiscr_natCast_of_neg_four_mul (by omega) hD_fund)) :
    ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      (((tunnellSeries 1).coeff n : ℤ) : ℂ) ^ 2 *
        ((lemniscateConstant / (4 * Real.sqrt (n : ℝ)) : ℝ) : ℂ) :=
  tunnell_central_value_mod8_eq_1_of_genusCountS hn hD_fund
    (genusCountS_of_fineInteriorS hn hD_fund _ hI)

end ClassS

section ClassU

variable {m : ℕ} [NeZero m]

/-- `FineBoundary (2m)` for `m ≡ 1 (mod 4)`. -/
theorem fineBoundary_two_mul (hm : m % 4 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ))) [NeZero (-(8 * m : ℤ)).natAbs] :
    FineBoundary (2 * m) hD_fund :=
  fineBoundary (by have := NeZero.pos m; omega) (Or.inr (by omega)) (by push_cast; ring) hD_fund

/-- **`GenusCountU` from the interior count alone.** -/
theorem genusCountU_of_fineInteriorU (hm : m % 4 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ))) [NeZero (-(8 * m : ℤ)).natAbs]
    (hDo : Int.IsFundamentalDiscr (m : ℤ)) (hI : FineInteriorU m hDo) :
    GenusCountU m hD_fund hDo :=
  genusCountU_of_fine hm hD_fund hDo (fineBoundary_two_mul hm hD_fund) hI

/-- **Tunnell's formula for `n = 2m`, `m ≡ 1 (mod 4)`, from the interior count alone**:
`L(f₃₂ ⊗ χ_{−8m}, 1) = b(m)²·ϖ/(2√(2m))`. -/
theorem tunnell_central_value_even_of_fineInteriorU (hm : m % 4 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ))) [NeZero (-(8 * m : ℤ)).natAbs]
    (hI : FineInteriorU m (isFundamentalDiscr_natCast_of_neg_eight_mul hm hD_fund)) :
    ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      (((tunnellSeries 2).coeff m : ℤ) : ℂ) ^ 2 *
        ((lemniscateConstant / (2 * Real.sqrt (2 * m : ℝ)) : ℝ) : ℂ) :=
  tunnell_central_value_even_of_genusCountU hm hD_fund
    (genusCountU_of_fineInteriorU hm hD_fund _ hI)

end ClassU

end TauTrack.GrossZagier.TunnellClasses
