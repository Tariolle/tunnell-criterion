
import TauTrack.CentralValue32.PeterssonNorm

set_option maxHeartbeats 1600000


/-!
With `f₃₂ = η(4z)²η(8z)²` (`eta32FormGamma0`) and `ϖ` the lemniscate constant:

* **`L_twistChiD_neg_eight_eta32`**: `L(f₃₂ ⊗ χ₋₈, 1) = ϖ/(2√2)`.

The proof is the Rankin–Selberg theorem
`RankinSelbergOne.petersson_trace_eq_central_L_product` at level `N = 32` and discriminant
`D = −8`,

`⟨f₃₂, tr_{256 → 32}(Θ · E₁^{(32, −8)})⟩ = (32/8π²)·√8·L(f₃₂, 1)·L(f₃₂ ⊗ χ₋₈, 1)`,

`Θ = 1/2 + Σ r(n) qⁿ` the theta series of `ℚ(√−2)`, read with the Petersson norm
`⟨f₃₂, f₃₂⟩ = ϖ²/(8π²)` (`peterssonNorm_eta32`) and `L(f₃₂, 1) = ϖ/4` (`centralValue32`):

* the trace is `32·Θ(z)·Θ(4z)` (`thetaTrace32Eight`, `coeff32_thetaTrace32Eight`);
* `32·Θ(z)·Θ(4z) − 8·f₃₂` (`eisPart32Eight`) satisfies `T₅ g = 6·g`
  (`heckeTNat_five_eisPart32Eight`, by the Sturm bound in the form
  `heckeTNat_five_eq_six_smul_of_coeff`), so it is orthogonal to `f₃₂` and
  `⟨f₃₂, 32·Θ(z)·Θ(4z)⟩ = 8·⟨f₃₂, f₃₂⟩` (`peterssonInnerCosetsMF_eta32_thetaTrace32Eight`).

Hence `8·ϖ²/(8π²) = (32/8π²)·2√2·(ϖ/4)·L(f₃₂ ⊗ χ₋₈, 1)`.

The integer tables: `thetaInt8 n` is the number of representations `n = x² + 2y²`, and
`traceInt8 k = 8·Σ_j thetaInt8(k − 4j)·thetaInt8(j)` are the coefficients of `32·Θ(z)·Θ(4z)`.
The numerical checks are in `scripts/numerics/petersson_norm_32.py`.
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

/-! ### The discriminant `−8` -/

/-- `−8` is a fundamental discriminant. -/
theorem isFundamentalDiscr_neg_eight : Int.IsFundamentalDiscr (-8) := by
  refine Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inr ⟨by decide, ?_, by decide⟩)
  rw [show (-8 : ℤ) / 4 = -(2 : ℕ) by decide]
  exact (Int.squarefree_natCast.mpr Nat.prime_two.squarefree).neg

instance : NeZero (-8 : ℤ).natAbs := ⟨by decide⟩

local notation "hD8" => isFundamentalDiscr_neg_eight

/-- The character `χ₋₈` on natural numbers, with integer values. -/
def chi8Int (d : ℕ) : ℤ :=
  if d % 8 = 1 then 1 else if d % 8 = 3 then 1 else if d % 8 = 5 then -1 else
    if d % 8 = 7 then -1 else 0

/-- `χ₋₈(d) = chi8Int d`. -/
theorem chiD_neg_eight_natCast (d : ℕ) :
    chiD hD8 ((d : ℕ) : ZMod (-8 : ℤ).natAbs) = (chi8Int d : ℂ) := by
  have h : chiD hD8 ((d : ℕ) : ZMod (-8 : ℤ).natAbs) = ((ZMod.χ₈' ((d : ℤ) : ZMod 8) : ℤ) : ℂ) := by
    dsimp [chiD]
    rw [show ((d : ℕ) : ZMod (-8 : ℤ).natAbs) = ((d : ℤ) : ZMod (-8 : ℤ).natAbs) by push_cast; rfl,
      TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
    exact congrArg (Int.cast : ℤ → ℂ)
      (TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_eight d)
  rw [h, ZMod.χ₈'_int_eq_if_mod_eight, chi8Int]
  congr 1
  have hlt : d % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have h2 : ((d : ℤ) % 2 = 0) ↔ (d % 8 = 0 ∨ d % 8 = 2 ∨ d % 8 = 4 ∨ d % 8 = 6) := by omega
  have h8 : ((d : ℤ) % 8 = 1 ∨ (d : ℤ) % 8 = 3) ↔ (d % 8 = 1 ∨ d % 8 = 3) := by omega
  simp only [h2, h8]
  interval_cases hd : d % 8 <;> simp

/-! ### The Hecke operator `T₅` and the central value -/

end TauTrack.CentralValue32
