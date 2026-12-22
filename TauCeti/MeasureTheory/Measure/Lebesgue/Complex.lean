/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.Equiv
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity
public import TauCeti.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.LinearAlgebra.Complex.Determinant
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
Mathlib's measurable equivalence `Complex.measurableEquivRealProd` is the map
`Complex.equivRealProdCLM` (`Complex.coe_measurableEquivRealProd_eq_equivRealProdCLM`).
The set `s ×ℂ t = {z | z.re ∈ s ∧ z.im ∈ t}` is measurable when `s` and `t` are
(`MeasurableSet.reProdIm`).
Coordinate lines and continuous graphs over compact intervals have zero planar Lebesgue measure,
so a half-disc `Ω ∩ {0 ≤ im}` agrees almost everywhere with its interior
(`TauCeti.inter_setOf_im_nonneg_ae_eq_interior`), and an integral over `ℂ` is the integral over
the open upper half-plane of the function plus its composition with conjugation
(`Complex.integral_eq_setIntegral_add_comp_conj`), and an almost-everywhere property on the upper
part of a set containing the conjugates of its lower points holds at the conjugate points of its
lower part (`TauCeti.ae_restrict_im_neg_of_ae_restrict_im_pos`).
Interchanging the real and imaginary coordinates preserves planar area. On a rectangle
`s ×ℂ t`, planar measure is the product of the restrictions to the sides
(`Complex.volume_reProdIm`, `Complex.volume_real_reProdIm_Icc` for the area), so a function of the
imaginary part integrable on a rectangle of positive width is integrable on the vertical side,
and a function of the real or imaginary part integrates by Fubini as the length of the other
side times its one-dimensional integral (`Complex.setLIntegral_reProdIm_comp_re`,
`Complex.setLIntegral_reProdIm_comp_im`).
Splitting complex vectors into real and imaginary blocks preserves product volume, using
Mathlib's `Complex.volume_preserving_equiv_real_prod` coordinatewise and
`PiLp.volume_preserving_toLp` for the Euclidean volume normalization.
The real coordinates `(x, y) ↦ x + y i` of the plane preserve area
(`Complex.measurePreserving_equivRealProdCLM_symm`), so integrals over preimages under them are
integrals over the plane (`Complex.setIntegral_preimage_equivRealProdCLM_symm`). Since the disc
`|w| ≤ r`, read in the real coordinates, lies in the square `‖z‖ ≤ r`, the integral of a
nonnegative function over the disc is at most its integral over any square `‖z‖ ≤ s` with `r ≤ s`
(`TauCeti.setIntegral_setOf_norm_equivRealProdCLM_symm_le_le`).
Multiplication by a complex number of modulus one is a rotation, so it preserves integrals
(`Complex.integral_comp_mul_left_of_norm_eq_one`).
Reflection across the imaginary axis transports integrability and integrals along preimages
(`Complex.integrableOn_comp_negConj_preimage`, `Complex.setIntegral_preimage_negConj`).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Complex

/-- A vertical coordinate line has zero planar area. -/
theorem volume_setOf_re_eq (c : ℝ) : volume {z : ℂ | z.re = c} = 0 := by
  have ht := volume_preserving_equiv_real_prod.measure_preimage_equiv
    ({c} ×ˢ (univ : Set ℝ))
  have hzero : (volume.prod volume) ({c} ×ˢ (univ : Set ℝ)) = 0 := by simp
  convert ht.trans hzero using 2
  ext z
  simp only [mem_preimage, measurableEquivRealProd_apply, mem_prod,
    mem_singleton_iff, mem_univ, and_true, mem_ofPred_eq]

end Complex

namespace TauCeti

open TopologicalSpace

end TauCeti
