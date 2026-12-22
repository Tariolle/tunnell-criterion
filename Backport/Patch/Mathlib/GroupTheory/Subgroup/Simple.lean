/-
Copyright (c) 2021 Aaron Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Anderson

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Order.Atoms
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic

/- Declarations of `Mathlib.GroupTheory.Subgroup.Simple` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Simple groups

This file defines `IsSimpleGroup G`, a class indicating that a group has exactly two normal
subgroups.

## Main definitions

- `IsSimpleGroup G`, a class indicating that a group has exactly two normal subgroups.

## Tags
subgroup, subgroups
-/

public section

variable {G : Type*} [Group G]
variable {A : Type*} [AddGroup A]

section

variable (G) (A)

variable {G} {A}

namespace IsSimpleGroup

/-- A group whose subgroups are only `⊥` and `⊤` is simple. -/
@[to_additive /-- An additive group whose subgroups are only `⊥` and `⊤` is simple. -/]
theorem of_isSimpleOrder [hG : IsSimpleOrder (Subgroup G)] : IsSimpleGroup G where
  exists_pair_ne := (Subgroup.nontrivial_iff.mp hG.toNontrivial).exists_pair_ne
  eq_bot_or_eq_top_of_normal H _ := eq_bot_or_eq_top H

open Subgroup

end IsSimpleGroup

end
