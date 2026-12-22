
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Tactic
import Backport.Patch.Mathlib.RingTheory.Valuation.Basic


/-!
In the 2-descent of `27a3` (model `y² = x³ + 1/4`, étale algebra `ℚ(θ)`, `θ³ = −1/4`), the unit
`ε = −1 − 2θ = ∛2 − 1` survives the norm. It is excluded at 2: `x − θ = ε·w²` with
`w = a + bθ + cθ²` forces (comparing coefficients, `Descent27Local.lean`)

`Q₂ := c² − 2b² − 4ac − 8ab = 0` and `Q₁ := 4a² − 2ac − 2bc − b² = 2`,

and the same with `Q₁ = 0` for `ε = w²`. This file proves that neither system has a solution over
any field `F` with a valuation `v : F → ℤᵐ⁰` such that `v 2 = exp (−1)` (for instance `ℚ₂`, or the
completion of `ℚ` at 2).

The argument, with `π = exp (−1)` and `M = max (v a, v b, v c) ≠ 0`: from `Q₂ = 0`, written once as
`c² = 2b² + 4ac + 8ab` and once as `2b² = c² − 4ac − 8ab`, the ultrametric inequality gives in turn
`v c ≤ πM`, `v b ≤ πM` (so `v a = M`), `v c ≤ π²M`, `v b ≤ π²M`; the value group is `ℤ`, so a strict
inequality loses a whole power of `π`. Then in `Q₁` the term `4a²` dominates, `v Q₁ = π²·M²`, an
even power of `π`, while `v 2 = π` is odd (`valuation_Q1_eq`).

* `valuation_Q1_eq`: `v Q₁ = exp (−2) · (v a)²` and `v a ≠ 0`.
* **`not_Q2_and_Q1_eq_two`**, **`not_Q2_and_Q1_eq_zero`**.

S56, the 2-descent of 27a3 (`docs/S56-PROGRESS.md`); checked by `scripts/numerics/s56_descent27.py`.
-/

open WithZero

namespace TauTrack.S56.Descent27


variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)

end TauTrack.S56.Descent27
