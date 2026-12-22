/-
Copyright (c) 2021 Kyle Miller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Miller

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Interval.Finset.Fin
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic

/- Declarations of `Mathlib.Data.Fin.Tuple.Sort` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Sorting tuples by their values

Given an `n`-tuple `f : Fin n → α` where `α` is ordered,
we may want to turn it into a sorted `n`-tuple.
This file provides an API for doing so, with the sorted `n`-tuple given by
`f ∘ Tuple.sort f`.

## Main declarations

* `Tuple.sort`: given `f : Fin n → α`, produces a permutation on `Fin n`
* `Tuple.monotone_sort`: `f ∘ Tuple.sort f` is `Monotone`
* `Tuple.sortDesc`: given `f : Fin n → α`, produces a permutation on `Fin n` sorting into decreasing
  order
* `Tuple.antitone_sortDesc`: `f ∘ Tuple.sortDesc f` is `Antitone`
* `Tuple.comp_sort_comp_rev_eq_comp_sortDesc`: sorting descending equals sorting ascending, reversed
-/

@[expose] public section

namespace Tuple

variable {n : ℕ}
variable {α : Type*} [LinearOrder α]

/-- `sortDesc f` is the permutation that orders `Fin n` according to the reverse order of the
outputs of `f`, so that `f ∘ sortDesc f` is decreasing.

Unlike `sort f ∘ Fin.revPerm`, which also arranges `f` in decreasing order, `sortDesc f` is a
*stable* sort: among indices with equal `f`-value it keeps their original order
(`isStable_sortDesc`), whereas `sort f ∘ Fin.revPerm` reverses it and so is stable only when `f`
is injective (`isStable_sort_comp_rev_iff`), in which case the two coincide
(`sort_comp_rev_eq_sortDesc_of_injective`). -/
def sortDesc (f : Fin n → α) : Equiv.Perm (Fin n) :=
  sort (OrderDual.toDual ∘ f)

theorem antitone_sortDesc (f : Fin n → α) : Antitone (f ∘ sortDesc f) := by
  have hmono : Monotone ((OrderDual.toDual ∘ f) ∘ sort (OrderDual.toDual ∘ f)) := monotone_sort _
  rw [Function.comp_assoc] at hmono
  exact monotone_toDual_comp_iff.mp hmono

end Tuple

namespace Tuple

open List

variable {n : ℕ} {α : Type*}

section

open Finset

variable {j : Fin n} {f : Fin n → α} [Preorder α] {a : α}

end

variable [LinearOrder α] {f : Fin n → α} {σ : Equiv.Perm (Fin n)}

end Tuple
