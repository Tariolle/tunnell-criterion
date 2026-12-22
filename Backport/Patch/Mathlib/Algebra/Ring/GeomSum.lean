/-
Copyright (c) 2019 Neil Strickland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Neil Strickland

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.Ring.Opposite
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic

/- Declarations of `Mathlib.Algebra.Ring.GeomSum` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Partial sums of geometric series in a ring

This file determines the values of the geometric series $\sum_{i=0}^{n-1} x^i$ and
$\sum_{i=0}^{n-1} x^i y^{n-1-i}$ and variants thereof.

Several variants are recorded, generalising in particular to the case of a noncommutative ring in
which `x` and `y` commute. Even versions not using division or subtraction, valid in each semiring,
are recorded.
-/

public section

open Finset MulOpposite

variable {R S : Type*}

section Semiring
variable [Semiring R] [Semiring S] {x y : R}

-- TODO: for consistency, the next two lemmas should be moved to the root namespace

end Semiring

section CommSemiring
variable [CommSemiring R]

variable [PartialOrder R] [AddLeftReflectLE R] [AddLeftMono R] [ExistsAddOfLE R] [Sub R]
  [OrderedSub R] {x y : R}

end CommSemiring

section Ring
variable [Ring R] {x y : R}

end Ring

section CommRing
variable [CommRing R]

/-- Summing `k` against the weights `x ^ k * (1 - x)` for `k < m`, plus `m` against the
boundary weight `x ^ m`, gives the geometric sum `∑ k ∈ Icc 1 m, x ^ k`. This is the identity
behind the mean of a censored geometric distribution: `x ^ k * (1 - x)` is the mass at `k` and
`x ^ m` the mass collected at `m`. -/
theorem sum_range_mul_geometric_add (x : R) (m : ℕ) :
    (∑ k ∈ range m, (k : R) * (x ^ k * (1 - x))) + (m : R) * x ^ m =
      ∑ k ∈ Finset.Icc 1 m, x ^ k := by
  induction m with
  | zero => simp
  | succ m ih => grind [sum_range_succ, sum_Icc_succ_top]

end CommRing

namespace Nat
variable {m k : ℕ} (x y n : ℕ)

end Nat
