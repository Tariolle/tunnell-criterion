/-
Copyright (c) 2024 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Algebra.Order.Group.Action
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic

/- Declarations of `Mathlib.Algebra.Order.Group.Action` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Results about `CovariantClass G α HSMul.hSMul LE.le`

When working with group actions rather than modules, we drop the `0 < c` condition.

Notably these are relevant for pointwise actions on set-like objects.
-/

public section

variable {ι : Sort*} {M α : Type*}

section Monoid

variable [Monoid M] [Preorder α] [MulAction M α] [CovariantClass M α HSMul.hSMul LE.le]

end Monoid

section Group

variable {G : Type*} [Group G] [PartialOrder α] [MulAction G α]
  [CovariantClass G α HSMul.hSMul LE.le]

/-- A group acting monotonically fixes `⊤`. -/
@[simp]
theorem smul_top [OrderTop α] (g : G) : g • (⊤ : α) = ⊤ := by
  simpa using smul_le_smul_left g (le_top : g⁻¹ • (⊤ : α) ≤ ⊤)

end Group
