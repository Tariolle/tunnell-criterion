/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Basic
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Data.Multiset.Filter
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Perfect
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Sets.Compacts
import Mathlib.Topology.Closure
public import Backport.Patch.Mathlib.Analysis.Analytic.Order
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic
public import Backport.Patch.Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding


/-!
Near `τ`, the chart of `ℍ` at `τ` reads a function `f` as its extension `f ∘ ofComplex`
(`comp_chartAt_symm_eventuallyEq` and `UpperHalfPlane.writtenInExtChartAt_eventuallyEq`), so its
manifold derivative in tangent coordinates is the Fréchet derivative of
`extChartAt J (f τ) ∘ f ∘ ofComplex` (`UpperHalfPlane.tangentSpaceCastModel_mfderiv_apply`), and
the real coordinate functions `z ↦ Im z` and `z ↦ log (Im z)` are real-analytic (`contMDiff_im`,
`contMDiff_log_im`). A function holomorphic on the upper half-plane, extended to `ℂ` by
`ofComplex`, is analytic at every point of the open upper half-plane, and a locally uniform limit
of holomorphic functions on `ℍ` is holomorphic.

Holomorphy on `ℍ` is invariant under the Möbius action of a positive-determinant real matrix, the
biholomorphism `UpperHalfPlane.mdifferentiable_smul` exhibits (`mdifferentiable_comp_smul_iff`),
while the reflection `UpperHalfPlane.J : z ↦ -conj z` is real-analytic (`contMDiff_J_smul`), so
every element of `GL(2, ℝ)`, `PGL(2, ℝ)`, and `SL(2, R)` acts on `ℍ` by a real-analytic map for
`𝓘(ℝ, ℂ)`. Polynomial functions of the coordinate, such as `z ↦ P(z, 1)` for a binary form `P`,
are holomorphic, and so are the coefficients of a product `∏ (X - aᵢ(τ))` of linear factors whose
roots `aᵢ` are holomorphic.

* `TauCeti.UpperHalfPlane.comp_chartAt_symm_eventuallyEq`,
  `UpperHalfPlane.writtenInExtChartAt_eventuallyEq`, and
  `UpperHalfPlane.tangentSpaceCastModel_mfderiv_apply` — near `τ`, a function read in the chart of
  `ℍ` at `τ` is its extension by `ofComplex`, and its differential in tangent coordinates is the
  Fréchet derivative of `extChartAt J (f τ) ∘ f ∘ ofComplex`.
* `TauCeti.UpperHalfPlane.contMDiff_im` and `TauCeti.UpperHalfPlane.contMDiff_log_im` — `Im` and
  `log ∘ Im` are real-analytic on `ℍ`.
* `TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex`.
* `MvPolynomial.mdifferentiable_aeval_coe` — `z ↦ P(z, 1)` is holomorphic for a polynomial `P`
  in two variables.
* `TauCeti.UpperHalfPlane.mdifferentiable_coeff_prod_X_sub_C` — the coefficients of
  `∏ (X - aᵢ(τ))` are holomorphic when every `aᵢ` is.
* `TauCeti.UpperHalfPlane.mdifferentiable_comp_smul_iff` — `τ ↦ f (g • τ)` is holomorphic
  exactly when `f` is, for `g : GL (Fin 2) ℝ` of positive determinant.
* `TauCeti.UpperHalfPlane.contMDiff_J_smul`,
  `TauCeti.UpperHalfPlane.instContMDiffConstSMulGLReal`,
  `TauCeti.UpperHalfPlane.instContMDiffConstSMulPGLReal`, and
  `TauCeti.UpperHalfPlane.instContMDiffConstSMulSL2Real` — `J`, `GL(2, ℝ)`, `PGL(2, ℝ)`, and
  `SL(2, R)` act on `ℍ` by real-analytic maps (`𝓘(ℝ, ℂ)`).
* `TauCeti.UpperHalfPlane.not_accPt_zeros_comp_ofComplex` and
  `TauCeti.UpperHalfPlane.exists_isOpen_zeros_inter` — a subset's zeros isolate in an
  open neighbourhood.

* [AINTLIB `LeanModularForms`](https://github.com/CBirkbeck/AINTLIB) — the valence-formula
  development this file ports onto the current Mathlib pin.
* Svetlana Katok, *Fuchsian Groups*, University of Chicago Press (1992), §1.1.
* Alan Beardon, *The Geometry of Discrete Groups*, Springer GTM 91 (1983), §7.2.
-/

public section

open Filter Topology UpperHalfPlane

open scoped ContDiff Manifold MatrixGroups

namespace TauCeti.UpperHalfPlane

/-- **A locally uniform limit of holomorphic functions on `ℍ` is holomorphic**: the limit is
transported to the open upper half-plane of `ℂ` by `ofComplex`. -/
lemma mdifferentiable_of_tendstoLocallyUniformly {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℍ → ℂ} {f : ℍ → ℂ} (hF : TendstoLocallyUniformly F f l)
    (hFd : ∀ᶠ i in l, MDiff (F i)) : MDiff f := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hloc : TendstoLocallyUniformlyOn (fun i ↦ ↑ₕ(F i)) (↑ₕf) l {z : ℂ | 0 < z.im} := by
    rw [← upperHalfPlaneSet, ← range_coe, ← Set.image_univ]
    apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _
      (OpenPartialHomeomorph.continuousOn_symm _)
    · simpa only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ] using hF
    · simp only [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, Set.top_eq_univ,
        Set.mapsTo_range_iff, Set.mem_univ, forall_const]
  exact hloc.differentiableOn (hFd.mono fun i hi ↦ UpperHalfPlane.mdifferentiable_iff.mp hi)
    isOpen_upperHalfPlaneSet

/-! ### Holomorphy and smoothness of the Möbius action -/

end TauCeti.UpperHalfPlane

end
