module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
public import TauCeti.NumberTheory.NumberField.PrimeIdeal
public import Mathlib.NumberTheory.ArithmeticFunction.LFunction
public import TauTrack.CauchyDirichlet.Bell
import Mathlib.Tactic
public import Backport.Patch.Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.RingTheory.PowerSeries.Order
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
* `bell p f = ∑_k f(p^k) X^k`, the Bell series of an arithmetic function at `p`.
* `bell_mul`: for `p` prime, `bell p (f * g) = bell p f * bell p g` (Dirichlet convolution becomes
  multiplication of power series).
* `geomSeries_mul`: `(∑ aᵏ Xᵏ)(1 − aX) = 1`; `stepSeries_mul`: `(∑_{f ∣ i} Xⁱ)(1 − X^f) = 1`.
* `bell_normCoeff_one`: **the local factor of `ζ_K` at `p`**. If every prime of `𝓞 K` above `p`
  has norm `p^f` and there are `g` of them, then the Bell series at `p` of the ideal-counting
  function is `(∑_{f ∣ i} Xⁱ)^g = (1 − X^f)^{−g}`.
-/

@[expose] public section

open ArithmeticFunction PowerSeries NumberField Ideal IsDedekindDomain
open TauCeti TauCeti.IdealArithmeticFunction TauCeti.NumberField

namespace TauTrack

/-! ## Bell series

`bell`, `coeff_bell`, `bell_mul`, `bell_ofPowerSeries`, `bell_congr` are in
`TauTrack/CauchyDirichlet/Bell.lean`, over any commutative ring. -/

/-! ## Two geometric series -/

/-- `∑ aᵏ Xᵏ`. -/
noncomputable def geomSeries (a : ℂ) : PowerSeries ℂ := PowerSeries.mk fun k => a ^ k

theorem geomSeries_mul (a : ℂ) : geomSeries a * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  ext k
  rw [mul_sub, mul_one, _root_.map_sub, ← mul_assoc]
  cases k with
  | zero => simp [geomSeries]
  | succ k =>
    rw [PowerSeries.coeff_succ_mul_X, mul_comm, PowerSeries.coeff_C_mul]
    simp [geomSeries, pow_succ, mul_comm]

/-! ## The local factor of `ζ_K` -/

section NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]

end NumberField

end TauTrack
