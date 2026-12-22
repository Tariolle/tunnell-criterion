/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Bornology.BoundedOperation
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Set.Function
public import Backport.Patch.Mathlib.Algebra.Algebra.Unitization
public import Backport.Patch.Mathlib.Algebra.Star.MonoidHom
public import Backport.Patch.Mathlib.Analysis.Asymptotics.Lemmas
public import Backport.Patch.Mathlib.Analysis.Complex.Exponential
public import Backport.Patch.Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Backport.Patch.Mathlib.Data.EReal.Inv
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.Topology.UnitInterval


/-!
Every real point lies in the closure of the open upper half-plane, so limits taken along the
half-plane at a real point are well posed; along them `Im z → 0⁺` and `Re z` tends to the real
point.  The half-plane is also unbounded: the positive imaginary axis runs off to infinity
inside it, so the filter along which it approaches infinity is nontrivial and limits taken along
it are unique.

For a function conjugation-symmetric near infinity, decay along the upper half-plane implies
decay along the whole plane, provided it is continuous at sufficiently distant real points.

A continuous injection of the closed upper half-plane sends every real point to the frontier of
the image of the open half-plane.  The inversion `w ↦ -w⁻¹` preserves the closed upper
half-plane, and so transfers limits at infinity in it to limits at `0`.  More generally, for real
`c` the Möbius map `z ↦ c - z⁻¹` exchanges `0` with infinity and infinity with `c`: a function
continuous on the closed upper half-plane with a limit at infinity, precomposed with this map and
given that limit at `0`, stays continuous there, and now tends at infinity to its value at `c`. If
the function is injective away from its zeros, so is the new one, provided the value at `0` is not
a nonzero value of the old one. Likewise, for a function `f` continuous on the closed upper
half-plane and tending to infinity there, the map `w ↦ b / (f (-w⁻¹) - c)` extended by `0` at the
origin is continuous, and, for `b ≠ 0`, injective when `f` is, on a half-ball where
`f (-w⁻¹) ≠ c` at nonzero `w`.

A function on the upper half-plane, extended to `ℂ` by `ofComplex`, is periodic with a real
period exactly when the original function is invariant under the corresponding translation.

A closed rectangle `[a, b] × [c, d]` with `0 < c` lies in `ℍ` and is compact there.

The real-part map `re : ℍ → ℝ` is continuous and open, so taking closures commutes with taking
preimages under it. In particular the closure of the open half-plane `{z | a < z.re}` is the
closed half-plane `{z | a ≤ z.re}`, and likewise for `{z | z.re < a}`.

Since `w ↦ re w + exp (im w) i` is a continuous bijection from `ℂ` onto `ℍ`, the complement of a
countable subset of `ℍ` is path connected and dense, as it is in the plane. Removing countably
many points, such as the vertices of a tessellation, therefore keeps `ℍ` connected.

* `TauCeti.add_mul_I_mem_upperHalfPlaneSet`: `x + y i ∈ ℂ₊` for `y > 0`.
* `Real.nhdsWithin_upperHalfPlaneSet_neBot`.
* `Real.tendsto_im_nhdsWithin_upperHalfPlaneSet`,
  `Real.tendsto_re_nhdsWithin_upperHalfPlaneSet`: the coordinates along the half-plane at a
  real point.
* `TauCeti.mem_closedBall_and_eq_of_tendsto` — transport a boundary limit through a map
  continuous on the closed unit disc.
* `TauCeti.tendsto_ofReal_mul_I_cobounded_inf_principal_upperHalfPlaneSet`: the positive
  imaginary axis approaches infinity inside the half-plane.
* `TauCeti.cobounded_inf_principal_upperHalfPlaneSet_neBot`.
* `TauCeti.tendsto_zero_cobounded_of_tendsto_upperHalfPlaneSet`.
* `TauCeti.tendsto_zero_cobounded_of_tendsto_mul_upperHalfPlaneSet`.
* `TauCeti.mem_frontier_image_upperHalfPlaneSet_of_im_eq_zero`.
* `TauCeti.notMem_image_upperHalfPlaneSet_of_im_eq_zero`.
* `TauCeti.im_neg_inv_nonneg`.
* `TauCeti.bijOn_const_sub_inv_upperHalfPlaneSet`.
* `TauCeti.tendsto_comp_neg_inv_nhdsWithin_zero`, `TauCeti.continuousOn_comp_neg_inv`.
* `TauCeti.continuousOn_update_comp_const_sub_inv`,
  `TauCeti.tendsto_update_comp_const_sub_inv_cobounded`,
  `TauCeti.insert_image_update_comp_const_sub_inv`,
  `TauCeti.injOn_update_comp_const_sub_inv`: moving infinity to a real point.
* `TauCeti.continuousOn_update_div_sub_neg_inv`, `TauCeti.injOn_update_div_sub_neg_inv`: the
  reciprocal `b / (f (-w⁻¹) - c)`, extended by `0` at the origin.
* `TauCeti.upperHalfPlaneOpens`: the upper half-plane as an open subset of `ℂ`.
* `TauCeti.UpperHalfPlane.periodic_comp_ofComplex_iff`.
* `TauCeti.UpperHalfPlane.closure_preimage_re`, `closure_setOfPred_lt_re`,
  `closure_setOfPred_re_lt`.
* `TauCeti.UpperHalfPlane.isCompact_setOf_re_mem_Icc_im_mem_Icc`: closed rectangles of positive
  height are compact.
* `Set.Countable.isPathConnected_compl_upperHalfPlane`,
  `Set.Countable.dense_compl_upperHalfPlane`: complements of countable sets.

* [Mathlib PR #39083](https://github.com/leanprover-community/mathlib4/pull/39083)
  (Chris Birkbeck) — the upstream draft the periodicity criterion ports onto the current
  Mathlib pin.
-/

public section

open Bornology Complex Filter Metric Set Topology UpperHalfPlane

namespace Real

end Real

namespace TauCeti

end TauCeti

namespace TauCeti.UpperHalfPlane

/-- A function `ℍ → α`, extended to `ℂ` via `ofComplex`, is periodic with real period `c` iff
the original function is invariant under translation by `c`. -/
lemma periodic_comp_ofComplex_iff {α : Type*} {f : ℍ → α} {c : ℝ} :
    Function.Periodic (f ∘ ofComplex) c ↔ ∀ τ : ℍ, f (c +ᵥ τ) = f τ := by
  constructor
  · intro h τ
    have := h ↑τ
    simp only [Function.comp_apply] at this
    -- Identify the translated coercion with the coercion of the translate, so both
    -- `ofComplex` applications land back on `ℍ`.
    rwa [show (τ : ℂ) + ↑c = ↑(c +ᵥ τ) by rw [coe_vadd]; ring, ofComplex_apply,
      ofComplex_apply] at this
  · intro h w
    rcases le_or_gt w.im 0 with hw | hw
    · exact congrArg f (ofComplex_apply_eq_of_im_nonpos (by simpa using hw) hw)
    · have hw' : 0 < (w + ↑c).im := by simpa using hw
      simp only [Function.comp_apply]
      -- Both points have positive imaginary part; identify the shifted point with the
      -- vector translate so the hypothesis applies.
      rw [ofComplex_apply_of_im_pos hw', ofComplex_apply_of_im_pos hw,
        show (⟨w + ↑c, hw'⟩ : ℍ) = c +ᵥ (⟨w, hw⟩ : ℍ) from _root_.UpperHalfPlane.ext
          (by simp [add_comm])]
      exact h _

end TauCeti.UpperHalfPlane

namespace Set.Countable

end Set.Countable

end
