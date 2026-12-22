/-
Copyright (c) 2025 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Order.Completion
public import Mathlib.Order.Concept
import Mathlib.Order.UpperLower.CompleteLattice
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic

/- Declarations of `Mathlib.Order.Completion` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Dedekind-MacNeille completion

The Dedekind-MacNeille completion of a partial order is the smallest complete lattice into which it
embeds.

The theory of concept lattices allows for a simple construction. In fact, `DedekindCut α` is simply
an abbreviation for `Concept α α (· ≤ ·)`. This means we don't need to reprove that this is a
complete lattice; instead, the file simply proves that any order embedding into another complete
lattice factors through it.

## Todo

- Make the `to_dual` tactic work so that some lemmas are created automatically, eg
  `DedekindCut.le_principal_iff` from `DedekindCut.principal_le_iff`.
  See [https://github.com/leanprover-community/mathlib4/pull/37939#discussion_r3328958630]

## Tags

Dedekind completion, Dedekind cut
-/

@[expose] public section

open Concept Set

variable {α β : Type*}


namespace DedekindCut

section Preorder
variable [Preorder α] [Preorder β]

@[simp] theorem left_mk (l r : Set α) (hl hr) : left (mk l r hl hr) = l := rfl
@[simp] theorem right_mk (l r : Set α) (hl hr) : right (mk l r hl hr) = r := rfl

end Preorder

section PartialOrder
variable [PartialOrder α]

end PartialOrder

section CompleteLattice
variable [CompleteLattice α] [PartialOrder β]

end CompleteLattice

section LinearOrder
variable [LinearOrder α]

end LinearOrder
end DedekindCut
