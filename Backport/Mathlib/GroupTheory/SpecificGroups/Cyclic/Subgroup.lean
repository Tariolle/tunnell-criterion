/-
Copyright (c) 2018 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl

Backported from Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 (used by TauCeti 0ebf08ec).
-/
module

public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps

/-!
# Subgroups of cyclic groups

Develop properties of finite cyclic groups and subgroups of cyclic groups.

## Main statements

* `isCyclic_of_prime_card` proves that a finite group of prime order is cyclic.
* `Subgroup.isCyclic` proves that subgroups of cyclic groups are cyclic.

## Tags

cyclic group
-/

@[expose] public section


variable {α G G' : Type*} {a : α}

section Cyclic

open Subgroup






variable [Group α] [Group G] [Group G']






















open Finset Nat

section Classical


end Classical





section

variable [Fintype α]


variable [DecidableEq α]




end

end Cyclic

end
