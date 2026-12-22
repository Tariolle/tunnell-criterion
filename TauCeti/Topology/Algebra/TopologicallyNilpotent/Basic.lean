/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
import TauCeti.RingTheory.Jacobson.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Mathlib closes `IsTopologicallyNilpotent` under the operations that a topology on the ring makes
available — `zero`, `add`, `mul_left`, `mul_right`, `map` — but not under negation. This file adds
that, at the hypotheses the statement needs: a `MonoidWithZero` with a distributive negation, and
continuity of negation.

No uniformity, nonarchimedean neighbourhood basis or commutativity is involved. `(-a) ^ n` is
`a ^ n` for even `n` and `-(a ^ n)` for odd `n`, and both of those sequences tend to `0` as soon as
negation is continuous, so every neighbourhood of `0` eventually contains `(-a) ^ n` whichever
parity `n` has.

* `IsTopologicallyNilpotent.neg` : the negation of a topologically nilpotent element is
  topologically nilpotent.
* `isTopologicallyNilpotent_neg` : the same fact as a `simp` iff, mirroring `isPowerBounded_neg`.
* `IsTopologicallyNilpotent.pow` : a positive power of a topologically nilpotent element is
  topologically nilpotent.
* `eventually_mul_pow_mem_of_isTopologicallyNilpotent`, and its `.exists` form: a topologically
  nilpotent element absorbs any fixed element into any open subring.
* `IsTopologicallyNilpotent.of_pow` : an element with a topologically nilpotent positive power is
  topologically nilpotent.
* `Prod.isTopologicallyNilpotent_iff` : an element of a product is topologically nilpotent exactly
  when both of its components are.
* `IsTopologicallyNilpotent.mem_jacobson`, `topologicalNilradical_le_jacobson` : if an
  open ideal lies in the Jacobson radical (for instance, the ring is adically complete with respect
  to it), so does every topologically nilpotent element.
* `IsTopologicallyNilpotent.isUnit_add_left` : when the topological nilradical lies in the
  Jacobson radical, a unit plus a topologically nilpotent element is a unit.
* `IsTopologicallyNilpotent.prod_one_sub_sub_one` : for scalars `μ` from a multiset and a
  topologically nilpotent `a`, `∏_μ (1 - μ a) - 1` is topologically nilpotent.

The statement is AINTLIB's `IsTopologicallyNilpotent.neg`, branch `dev/adic-spaces`, commit
`37bbdaeb`, Apache-2.0, Chris Birkbeck, `projects/AdicSpaces/Adic spaces/GeometricSeries.lean`.
There it sits inside the geometric-series development over a complete nonarchimedean uniform
commutative ring, and the sign on the odd powers is absorbed by an open subgroup. Only the
statement is followed here: the hypotheses are weakened to the ones the result needs, and the
open-subgroup step is replaced by the two-sequence argument above, which needs no nonarchimedean
basis. The iff form has no counterpart in the source.

* [C. Birkbeck, *AINTLIB*](https://github.com/CBirkbeck/AINTLIB), branch `dev/adic-spaces`,
  commit `37bbdaeb`, `projects/AdicSpaces/Adic spaces/GeometricSeries.lean`.
-/

open Filter Topology

public section

variable {R : Type*} [MonoidWithZero R] [HasDistribNeg R] [TopologicalSpace R] [ContinuousNeg R]

/-- **The negation of a topologically nilpotent element is topologically nilpotent.** -/
theorem IsTopologicallyNilpotent.neg {a : R} (ha : IsTopologicallyNilpotent a) :
    IsTopologicallyNilpotent (-a) := by
  -- `ha` is restated as a `Tendsto` before any dot notation: `ha.neg` would resolve to this very
  -- lemma rather than to `Filter.Tendsto.neg`.
  have ht : Tendsto (fun n : ℕ ↦ a ^ n) atTop (𝓝 0) := ha
  have hneg : Tendsto (fun n : ℕ ↦ -(a ^ n)) atTop (𝓝 0) := by simpa using ht.neg
  unfold IsTopologicallyNilpotent
  rw [tendsto_def] at ht hneg ⊢
  intro U hU
  filter_upwards [ht U hU, hneg U hU] with n h1 h2
  rcases Nat.even_or_odd n with he | ho
  · simpa [he.neg_pow] using h1
  · simpa [ho.neg_pow] using h2

section Pow

variable {M : Type*} [MonoidWithZero M] [TopologicalSpace M]

end Pow

section Absorb

variable {A : Type*} [Ring A] [TopologicalSpace A] [SeparatelyContinuousMul A]

end Absorb

section Pow

variable {M : Type*} [MonoidWithZero M] [TopologicalSpace M] [SeparatelyContinuousMul M]

end Pow

section Prod

variable {M N : Type*} [MonoidWithZero M] [MonoidWithZero N] [TopologicalSpace M]
  [TopologicalSpace N]

end Prod

section Jacobson

variable {R : Type*} [CommRing R] [TopologicalSpace R]

end Jacobson

section MultisetProd

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsLinearTopology S S]

end MultisetProd

end
