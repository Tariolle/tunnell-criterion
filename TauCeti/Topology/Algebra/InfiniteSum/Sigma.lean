/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import TauCeti.Order.Filter.AtTopBot.Finset
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Mathlib's `HasSum.sigma` regroups a series over a sigma type into the sums of its fibres, which
needs a regular topology and continuous addition to take the fibre sums. When every fibre is
finite the fibre sums are finite sums, and the regrouping holds in any topological additive monoid.
In particular a series over `A × A` can be regrouped along the antidiagonals `i + j = n`.

* `HasSum.sigma_of_finite`: a series over `Σ b, γ b` with finite fibres sums to the same value
  when grouped by `b`.
* `HasSum.sum_antidiagonal`: a series over `A × A` sums to the same value when grouped along the
  antidiagonals.
-/

public section

open Finset Filter

/-- **Regrouping along finite fibres.** If a family over a sigma type with finite fibres sums to
`a`, then so does the family of its fibre sums. No regularity of the topology is needed. -/
@[to_additive]
theorem HasProd.sigma_of_finite {α β : Type*} {γ : β → Type*} [CommMonoid α] [TopologicalSpace α]
    [∀ b, Fintype (γ b)] {f : (Σ b, γ b) → α} {a : α} (ha : HasProd f a) :
    HasProd (fun b ↦ ∏ c, f ⟨b, c⟩) a := by
  classical
  -- the partial products over finite sets of `b` are partial products of `ha`
  exact (ha.comp TauCeti.tendsto_finset_sigma_univ_atTop).congr fun s ↦ by
    simp [Finset.prod_sigma]
