module

public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
The shear `φ(u, v) = (u, h(u) + v)` maps the rectangle `[a₁, b₁] × [a₂, b₂]` onto the region
between the graphs of `h + a₂` and `h + b₂` over `[a₁, b₁]`. It has Jacobian `1`, so it
preserves area, and the pull-back of a one-form `P dx + Q dy` is
`(P ∘ φ + h' · Q ∘ φ) du + (Q ∘ φ) dv`, whose curl is `(∂ₓQ − ∂ᵧP) ∘ φ` (the `h''` term is
multiplied by `du(∂ᵥ) = 0`). Mathlib's divergence theorem on the rectangle then gives Green's
theorem for the sheared region (`integral_curl_shear`):

`∫_{[a, b]} (∂ₓQ − ∂ᵧP)(φ p) dp = ∫_{bottom} (P + h' Q) du − ∫_{top} (P + h' Q) du
  + ∫_{right} Q dv − ∫_{left} Q dv`.

With `h(u) = √(1 − u²)` on `[−½, ½]` the region is the standard fundamental domain of `SL(2, ℤ)`
cut off along the translate `h + L` of its lower arc; the bottom edge is the arc from `ρ` to
`ρ + 1`, the sides are the vertical lines `Re z = ±½`. This is the analytic input to Haberland's
formula (ROADMAP S34(c), `docs/PROOF-OUTLINES.md`).
-/

@[expose] public section

open MeasureTheory Set

namespace TauTrack.Haberland

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The shear `(u, v) ↦ (u, h u + v)`. -/
def shear (h : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, h p.1 + p.2)

@[simp]
theorem shear_apply (h : ℝ → ℝ) (u v : ℝ) : shear h (u, v) = (u, h u + v) := rfl

/-! ## The complex form `G dz̄` -/

open Complex ComplexConjugate

/-- `(x, y) ↦ x + i y`. -/
noncomputable def toC : ℝ × ℝ →L[ℝ] ℂ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)

theorem toC_apply (p : ℝ × ℝ) : toC p = p.1 + p.2 * I := Complex.equivRealProdCLM_symm_apply p

/-! ## The lower arc of the fundamental domain -/

end TauTrack.Haberland
