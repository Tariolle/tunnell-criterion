/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.Deriv
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
`LSeries.differentiable_sum_term` states that a finite sum of Dirichlet terms is entire.
It supplies the correction to a holomorphic continuation after finitely many coefficient changes.
-/

public section

namespace LSeries

/-- A finite Dirichlet polynomial is entire, including at `s = 0`. -/
theorem differentiable_sum_term (c : ℕ → ℂ) (S : Finset ℕ) :
    Differentiable ℂ (fun s ↦ ∑ n ∈ S, LSeries.term c s n) :=
  Differentiable.fun_sum fun n _ s ↦ (LSeries.hasDerivAt_term c n s).differentiableAt

end LSeries
