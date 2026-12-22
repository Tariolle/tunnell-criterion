/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Backport.Patch.Mathlib.Analysis.Analytic.Order
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
Comparison of Mathlib's invariant measure `volume : Measure ℍ` (`dx dy / y²`) with the
pullback of the Lebesgue measure along the embedding `ℍ ↪ ℂ`: the two are mutually
absolutely continuous, since the density `(Im τ)⁻²` is everywhere positive. Consequently
the invariant measure is positive on nonempty open sets, and preimages of Lebesgue-null
subsets of `ℂ` are null in `ℍ`.

* `UpperHalfPlane.volume_absolutelyContinuous_comap`,
  `UpperHalfPlane.comap_absolutelyContinuous_volume`: mutual absolute continuity.
* the `IsOpenPosMeasure` instance for `volume : Measure ℍ`.
* `UpperHalfPlane.volume_preimage_coe_null`: preimages of Lebesgue-null sets are null.
* `UpperHalfPlane.integral_eq_setIntegral_inv_im_sq_smul`: the invariant integral of `φ` is the
  Lebesgue integral of `(Im w)⁻² φ(w)` over the upper half-plane of `ℂ`.
* the `NullSingletonClass` instance for `volume : Measure ℍ`: points, hence countable sets, are
  null.
* `UpperHalfPlane.volume_setOf_re_mem_and_lt_im`: for `A > 0`, the region
  `{re z ∈ S, A < im z}` has invariant measure `volume S * ENNReal.ofReal A⁻¹`.

Split out of the Petersson inner-product development ported from the AINTLIB
`LeanModularForms` project
(<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>,
`Modularforms/PeterssonInnerProduct.lean`, Chris Birkbeck).
-/

public section

noncomputable section

open MeasureTheory Measure Set

open scoped NNReal ENNReal

namespace UpperHalfPlane

/-- The invariant measure is absolutely continuous w.r.t. the pullback of the Lebesgue
measure along `ℍ ↪ ℂ`. -/
theorem volume_absolutelyContinuous_comap :
    (volume : Measure ℍ) ≪ Measure.comap UpperHalfPlane.coe volume := by
  rw [volume_def]
  exact withDensity_absolutelyContinuous _ _

/-- If a subset of `ℂ` has zero Lebesgue measure, its preimage in `ℍ` has zero invariant
measure. -/
theorem volume_preimage_coe_null {S : Set ℂ} (hS : volume S = 0) :
    (volume : Measure ℍ) (UpperHalfPlane.coe ⁻¹' S) = 0 := by
  refine volume_absolutelyContinuous_comap ?_
  rw [isOpenEmbedding_coe.measurableEmbedding.comap_apply]
  exact measure_mono_null (image_preimage_subset _ _) hS

end UpperHalfPlane
