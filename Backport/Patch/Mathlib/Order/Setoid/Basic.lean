/-
Copyright (c) 2019 Amelia Livingston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Amelia Livingston, Bryan Gin-ge Chen

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Data.Setoid.Basic
public import Mathlib.Logic.Function.Const
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.GaloisConnection.Basic
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic

/- Declarations of `Mathlib.Order.Setoid.Basic` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Equivalence relations

This file defines the complete lattice of equivalence relations on a type, results about the
inductively defined equivalence closure of a binary relation, and the analogues of some isomorphism
theorems for quotients of arbitrary types.

## Implementation notes

The complete lattice instance for equivalence relations could have been defined by lifting
the Galois insertion of equivalence relations on α into binary relations on α, and then using
`CompleteLattice.copy` to define a complete lattice instance with more appropriate
definitional equalities (a similar example is `Filter.CompleteLattice` in
`Mathlib/Order/Filter/Basic.lean`). This does not save space, however, and is less clear.

Partitions are not defined as a separate structure here; users are encouraged to
reason about them using the existing `Setoid` and its infrastructure.

## Tags

setoid, equivalence, iseqv, relation, equivalence relation
-/

@[expose] public section

variable {α β γ : Type*}

namespace Setoid

open scoped Function -- required for scoped `on` notation

@[simp]
lemma coe_symm_quotientBotEquiv : ⇑(quotientBotEquiv (α := α)).symm = Quotient.mk ⊥ := rfl

section EqvGen

open Relation

end EqvGen

open Function

variable (r : Setoid α) (f : α → β)

variable {r f}

variable (r f)

variable {r f}

open Quotient

end Setoid
