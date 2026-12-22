
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Backport.Patch.Mathlib.Data.Nat.Squarefree
import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Backport.Patch.Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
import Backport.Patch.Mathlib.RingTheory.Int.Basic
import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
import Backport.Patch.Mathlib.RingTheory.PowerSeries.Order
import Backport.Patch.Mathlib.RingTheory.Trace.Basic
import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
For odd `p` and every `T = p^α T₀` with `T₀ = (n, r, m)` primitive at `p`, `Δ(T₀) = p^{2β}Δ₁` with
`p ∤ Δ₁` (`χ = (Δ₁/p)`) or `p ∥ Δ₁` (`χ = 0`):

  `(1 − χpX) L_p(T, X) = (1 − X)(1 − p²X²) F_p(T, X)`,
  `F_p(T, X) = Σ_{i ≤ α} (p²X)^i G_{β+α−i}(X)`,   `G_{b+1} = 1 − χpX + p³X² G_b`,  `G_0 = 1`,

and `G_b = Σ_{j ≤ b} (p³X²)^j − χpX Σ_{j < b} (p³X²)^j` is Kaufhold's polynomial (`kaufhold`).
At `X = p^{−k}`, `p^{(2k−3)b} G_b(p^{−k}) = σ_{2k−3}(p^b) − χp^{k−2}σ_{2k−3}(p^{b−1})`, the `p`-part
of the divisor sum in Cohen's `H(k − 1, N)`, and `F_p(T, p^{−k})` is the local form of Maass's
`Σ_{d ∣ (n, r, m)} d^{k−1} H(k − 1, N/d²)` (`cohen_G`, `cohen_F`).

Everything is read off the whole-cone sums `C_T(K) = Z(p^K, p^K)`, `c_T = Σ_K C_T(K)X^K`, with
`L_p(T, X) = (1 − X) c_T` (`locSer_eq`).

* **The content tower** (`cSer_content_prim`, `cSer_content_imprim`, `content_tower`): from
  `C_{pT}(j + 2) = p² Hens_{j+1}(T) + p³ C_T(j)` (Hensel in counting form, `zSum_content`) and the free
  digit, `c_{pT} = Q + (p²X + p³X²)c_T − p⁵X³ c_{T'}` (`T = pT'`; no last term for primitive `T`),
  `Q = 1 − p²X²`. This closes on itself: for any chain `c_{b+1} = Q + p³X² c_b` through `c_{T₀}`,
  `c_{p^αT₀} = Σ_{i ≤ α} (p²X)^i c_{β+α−i}`. That is Cohen's divisor sum over `d ∣ p^α`, produced by
  the content of `T`.
* **The conductor chain** (`cSer_sublattice`): the sublattice move is `c_{T[g]} = Q + p³X² c_T`.
* **The base** (`cSer_eq_of_disc`): for `p ∤ n` the local factor depends only on `Δ` (it counts the
  square roots of `Δ`, `S65/PluckerRootCount.lean`), so `T₀` may be replaced by
  `(1, p^β r, p^{2β} m₁)` with the same discriminant, which is `T₁[g^β]` for `T₁ = (1, r, m₁)`, and
  `c_{T₁}` is the good factor `1 + χpX` or the ramified factor `Q`. The swap `(n, r, m) ↦ (m, r, n)`
  covers `p ∤ m`; if `p` divides both, `p ∤ r` and `p` is good.
-/

open Complex PowerSeries
open scoped Real

namespace TauTrack.Siegel

section Series

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### The content tower -/

/-! ### The conductor chain, the swap and the bases -/

/-! ### Kaufhold's polynomial -/

/-! ### The conductor chain from `T₁ = (1, r, m₁)` -/

/-! ### Kaufhold's identity for every `T` at odd `p` -/

/-! ### Cohen's local factor -/

/-- `σ(n) = Σ_{i < n} P^i`, `P = p^{2k−3}`. -/
noncomputable def sigP (P : ℂ) (n : ℕ) : ℂ := ∑ i ∈ Finset.range n, P ^ i

end Series

end TauTrack.Siegel
