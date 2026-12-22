/-
Copyright (c) 2015 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Mario Carneiro

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Logic.Equiv.Set
public import Mathlib.Data.Set.Function
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod

/- Declarations of `Mathlib.Logic.Equiv.Set` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Equivalences and sets

In this file we provide lemmas linking equivalences to sets.

Some notable definitions are:

* `Equiv.ofInjective`: an injective function is (noncomputably) equivalent to its range.
* `Set.equivOfEq`: two equal sets are equivalent as types.
* `Equiv.Set.union`: a disjoint union of sets is equivalent to their `Sum`.

This file is separate from `Equiv/Basic` such that we do not require the full lattice structure
on sets before defining what an equivalence is.
-/

@[expose] public section

open Function Set

universe u v w z

variable {α : Sort u} {β : Sort v} {γ : Sort w}

namespace EquivLike

end EquivLike

namespace Set
variable {α : Type*} {s t : Set α}

end Set

namespace Equiv
variable {α β : Type*}

-- Increased priority so this fires before `image_subset_iff`

-- Increased priority so this fires before `image_subset_iff`

-- `@[simp]` doesn't like these lemmas, as it uses `Set.image_congr'` to turn `Equiv.prodAssoc`
-- into a lambda expression and then unfold it.

-- We could construct this using `Equiv.Set.image e s e.injective`,
-- but this definition provides an explicit inverse.

section order

variable {α β : Type*} [Preorder α] [Preorder β] {e : α ≃ β} (s : Set α)

end order

namespace Set

@[simp]
theorem coe_univ (α) : ⇑(Equiv.Set.univ α) = (↑) := rfl

end Set

-- See also `Equiv.sigmaFiberEquiv`.

-- See also `Equiv.ofFiberEquiv`.

end Equiv

section Swap

variable {α : Type*} [DecidableEq α] {a b : α} {s : Set α}

end Swap
