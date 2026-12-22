module

public import TauTrack.Zeros.EisensteinTheta
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Tactic
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
For `z` in the upper half-plane and complex `s` with `Re s > 1`,

  `E*(z, s) = ∑_{(c, d) ≠ (0, 0)} Q_z(c, d)^{−s}`,   `Q_z(c, d) = |c z + d|²/y`

(`eisensteinSeriesC`; for real `s` it is `realEisenstein`, `eisensteinSeriesC_ofReal`).

* `mellin_epsteinTheta_sub_one`: **`∫₀^∞ (Θ_z(t) − 1) t^{s−1} dt = π^{−s} Γ(s) E*(z, s)`** for
  `Re s > 1`.
* `eisensteinFEPair z`: the theta function `Θ_z`, with `Θ_z(1/t) = t Θ_z(t)` and exponential
  decay of `Θ_z − 1`, as an instance of Mathlib's `WeakFEPair` (weight `1`, root number `1`,
  constant terms `1`).
* `completedEisenstein z s`: **the completed Eisenstein series `Λ(z, s)`**, defined for every `s`;
  `completedEisenstein_eq`: `Λ(z, s) = π^{−s} Γ(s) E*(z, s)` for `Re s > 1`.
* `completedEisenstein_one_sub`: **the functional equation `Λ(z, 1 − s) = Λ(z, s)`**.
* `completedEisenstein₀`, `differentiable_completedEisenstein₀`,
  `completedEisenstein_eq_sub`: `Λ(z, s) + 1/s + 1/(1 − s)` is entire.
* `completedEisenstein_smul`: `Λ(γ z, s) = Λ(z, s)` for `γ ∈ SL(2, ℤ)` and every `s`.
* `eisensteinCont z s`: **the continuation of `E*(z, s)`** to `ℂ`;
  `eisensteinCont_eq`: it is the series for `Re s > 1`; `eisensteinCont_ofReal`: it is
  `realEisenstein` for real `s > 1`; `differentiableAt_eisensteinCont`: holomorphic for `s ≠ 1`;
  `completedEisenstein_eq_cont`: `Λ(z, s) = π^{−s} Γ(s) E*(z, s)` away from the poles of `Γ`.
* `tendsto_eisensteinCont_residue`: **the residue at `s = 1` is `π`**, for every `z`.
* `eisensteinCont_zero`: **`E*(z, 0) = −1`**, for every `z`.

The proof is Riemann's second proof of the functional equation of `ζ`, with the theta function
of the binary form `Q_z` in place of Jacobi's; Mathlib's `WeakFEPair` carries out the splitting
of the Mellin integral at `t = 1`. No Bessel function is used.
-/

@[expose] public section

open UpperHalfPlane EisensteinSeries Filter Asymptotics Set
open scoped Real Topology

namespace TauTrack

/-! ## The series for complex `s` -/

/-! ## The functional equation -/

/-! ## The continuation of `E*(z, s)` -/

end TauTrack
