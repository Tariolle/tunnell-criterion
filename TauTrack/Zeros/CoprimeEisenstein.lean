module

public import TauTrack.Zeros.RealEisenstein
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.Normed.Lp.LpEquiv
public import Backport.Patch.Mathlib.Data.Fin.Tuple.Sort
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Rank
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
`E*(z, s)` is the sum of `y^s/|c z + d|^{2s}` over all pairs `(c, d)`. The sum over the coprime
pairs,

  `E(z, s) = ∑_{gcd(c, d) = 1} y^s / |c z + d|^{2s}` (`coprimeEisenstein`),

is the Eisenstein series in the usual sense: its terms are `Im(γ z)^s`, one for each bottom row
`(c, d)` of a matrix `γ ∈ SL(2, ℤ)` (`epsteinTerm_bottomRow`), so it is `2 ∑_{γ ∈ Γ_∞ \ Γ}
Im(γ z)^s`.

* `realEisenstein_eq_tsum_mul_coprimeEisenstein`, `realEisenstein_eq_riemannZeta_mul`:
  **`E*(z, s) = ζ(2s) E(z, s)`** for `s > 1`. Proof: sort the pairs by their greatest common
  divisor `n`; the pairs with gcd `n` are `n` times the coprime pairs, and the term is homogeneous
  of degree `−2s`.
* `coprimeEisenstein_smul`: `E(γ z, s) = E(z, s)` for `γ ∈ SL(2, ℤ)`.
* `im_sq_mul_laplacian_coprimeEisenstein`: **`y² Δ E(·, s) = s (s − 1) E(·, s)`**.
-/

@[expose] public section

open InnerProductSpace Laplacian UpperHalfPlane EisensteinSeries Matrix
open scoped MatrixGroups

namespace TauTrack

end TauTrack
