/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Winding.Number.AbsolutelyContinuous
public import Mathlib.Analysis.Convex.Star
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Proximity
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.Analysis.ConstantSpeed
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Path
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
A closed absolutely continuous curve contained in a set `Ω` that is star-shaped about `x` has
winding number `0` about every point outside `Ω`, by straight-line contraction to the constant
curve at `x`. Consequently, two absolutely continuous paths in `Ω` sharing both endpoints have
the same winding number about every point outside `Ω`.

* S. Lang, *Complex Analysis*, Ch. IV.
-/

public section

open Set

namespace TauCeti.Contour

variable {γ γ₀ γ₁ : ℝ → ℂ} {a b : ℝ} {w : ℂ}

/-- **The winding number of a closed absolutely continuous curve vanishes outside any star-shaped
set containing its trace.** -/
theorem _root_.AbsolutelyContinuousOnInterval.windingNumber_eq_zero_of_starConvex
    {Ω : Set ℂ} {x : ℂ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hstar : StarConvex ℝ x Ω) (hclosed : γ a = γ b)
    (hγΩ : ∀ t ∈ uIcc a b, γ t ∈ Ω) (hw : w ∉ Ω) :
    windingNumber γ a b w = 0 := by
  let c : ℝ → ℂ := Function.const ℝ x
  have hc : AbsolutelyContinuousOnInterval c a b :=
    (LipschitzWith.const x).lipschitzOnWith.absolutelyContinuousOnInterval
  have hseg : ∀ t ∈ uIcc a b, w ∉ segment ℝ (γ t) (c t) := by
    intro t ht hwt
    rw [segment_symm] at hwt
    exact hw (hstar.segment_subset (hγΩ t ht) hwt)
  rw [← hγ.windingNumber_eq_of_notMem_segment hc hclosed rfl hseg]
  exact windingNumber_const x a b w

/-- **A closed absolutely continuous curve in a star-shaped set is null-homologous there.** -/
theorem _root_.AbsolutelyContinuousOnInterval.isNullHomologous_of_starConvex
    {Ω : Set ℂ} {x : ℂ} (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hstar : StarConvex ℝ x Ω) (hclosed : γ a = γ b)
    (hγΩ : ∀ t ∈ uIcc a b, γ t ∈ Ω) :
    IsNullHomologous γ a b Ω :=
  isNullHomologous_iff.mpr fun _ hw ↦
    hγ.windingNumber_eq_zero_of_starConvex hstar hclosed hγΩ hw

end TauCeti.Contour
