/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Topology.Order.ProjIcc
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
On a nondegenerate closed time interval `a < b`, derivatives at the endpoints are one-sided.
An interior derivative with a continuous extension to the closed interval is the derivative
within that interval, including at its endpoints (this also holds for `b ≤ a`, where the interval
has at most one point). For `a < b`, applying this observation successively identifies every field
of a continuous derivative jet with `iteratedDerivWithin`; on a singleton the interior conditions
are vacuous and the higher fields are arbitrary, so this identification needs `a < b`.

The jet criterion `contDiffOn_Icc_iff_exists_continuous_jet` characterizes finite-order
smoothness on a closed interval, degenerate or not, using only continuous fields and ordinary
interior derivatives. It allows time derivatives of functions on closed slabs to be specified by
continuous extensions without choosing an extension of the function outside the slab.
The codomain may itself be a space of continuous multilinear maps.

The endpoint argument uses Mathlib's
`hasFDerivWithinAt_closure_of_tendsto_fderiv`; higher orders use
`iteratedDerivWithin_succ` and the native criterion for `ContDiffOn` in terms of iterated
derivatives. No completeness assumption on the codomain is needed.

`ContDiffOn.isBounded_image_deriv` bounds the derivative of a `C¹` function on a closed interval:
it agrees with the continuous within-interval derivative away from the two endpoints.
`ContDiffOn.union_Icc_of_derivWithin_eq` glues `C¹` smoothness across an interior point when the
two one-sided within-interval derivatives agree there.

Let `v : ℝ → F` be `C¹`, with values in a real Banach space, and suppose that on `(a, b)` its
derivative has a derivative `h` that extends continuously to `[a, b]`. Then `v` is `C²` on the
closed interval in the strongest sense (`TauCeti.exists_contDiff_two_eqOn_and_deriv_deriv_eq`): it
agrees on `[a, b]`, together with its derivative, with a `C²` function `w` on `ℝ` whose second
derivative is the constant extension `h ∘ projIcc a b` of `h`. So any modulus of continuity of `h`
on `[a, b]`, such as a Hölder bound, is a global modulus of continuity of `w''`, since
`projIcc a b` is `1`-Lipschitz.

The function `w` is obtained by integrating `h ∘ projIcc a b` twice, starting from `v a` and
`v' a`; the fundamental theorem of calculus on `[a, b]` identifies the integrals with `v` and `v'`
there. The first integration is the `C¹` statement
`ContinuousOn.contDiff_and_deriv_const_add_integral_comp_projIcc`: for `g` continuous on `[a, b]`,
`t ↦ c + ∫ s in a..t, g (projIcc a b s)` is `C¹` with derivative `g ∘ projIcc a b`.
-/

public section

open Set Filter Topology
open scoped ContDiff

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {a b : ℝ} {f g : ℝ → F}

end TauCeti

/-- The derivative of a function that is `C¹` on a closed interval has bounded image on that
interval. At the two endpoints `deriv f` may differ from the one-sided derivative, but these
contribute only two values. -/
theorem ContDiffOn.isBounded_image_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {a b : ℝ} {n : ℕ∞ω} (hf : ContDiffOn ℝ n f (Icc a b)) (hn : 1 ≤ n) :
    Bornology.IsBounded (deriv f '' Icc a b) := by
  rcases lt_or_ge a b with hab | hba
  swap
  · exact ((subsingleton_Icc_of_ge hba).image _).finite.isBounded
  have hdw : Bornology.IsBounded (derivWithin f (Icc a b) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn
      (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) hn)).isBounded
  refine (hdw.union (Set.toFinite {deriv f a, deriv f b}).isBounded).subset ?_
  rintro y ⟨t, ht, rfl⟩
  rcases eq_or_ne t a with rfl | hta
  · simp
  rcases eq_or_ne t b with rfl | htb
  · simp
  exact Or.inl ⟨t, ht, derivWithin_of_mem_nhds (Icc_mem_nhds (ht.1.lt_of_ne' hta)
    (ht.2.lt_of_ne htb))⟩
