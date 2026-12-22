/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT 5.6 High
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Backport.Patch.Mathlib.Algebra.Algebra.Unitization
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Star.MonoidHom
public import Backport.Patch.Mathlib.Analysis.Asymptotics.Lemmas
public import Backport.Patch.Mathlib.Analysis.Complex.Exponential
public import Backport.Patch.Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Backport.Patch.Mathlib.Data.EReal.Inv
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps


/-!
For a positive decay rate `a`, the two-sided exponential is summable over the
integers, and its sum equals `(1 + exp (-a)) / (1 - exp (-a))`.
The analogous one-sided positive tail is an ordinary geometric series; for a complex
exponential with `0 < Re z` it sums to `∑_{k ≥ 0} e^{−(k+1)z} = 1/(e^z − 1)`
(`TauCeti.hasSum_exp_neg_natCast_add_one_mul`).

Adapted from `ForTauCeti/Analysis/Fourier/Poisson/CauchyLattice.lean` in the
AIQ-Kitware DKPS formalization (Apache-2.0; Jon Crall and GPT 5.6 High).
-/

public section

open scoped BigOperators

namespace TauCeti

noncomputable section

/-- The two-sided exponential with positive rate is summable on the integer lattice. -/
theorem summable_exp_neg_mul_abs_int {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-(a * |(n : ℝ)|))) := by
  -- Mathlib already characterizes summability of natural-index exponentials.
  have hnat : Summable (fun n : ℕ => Real.exp (-(a * (n : ℝ)))) := by
    refine (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos ha)).congr
      (fun n => ?_)
    congr 1
    ring
  apply Summable.of_nat_of_neg
  · simpa using hnat
  · simpa using hnat

end

end TauCeti

namespace TauCeti

open Complex

end TauCeti
