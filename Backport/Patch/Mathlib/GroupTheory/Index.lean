/-
Copyright (c) 2021 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.GroupWithZero.Subgroup
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.NatCard
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.Algebra.Order.Hom.MonoidWithZero
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite

/- Declarations of `Mathlib.GroupTheory.Index` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Index of a Subgroup

In this file we define the index of a subgroup, and prove several divisibility properties.
Several theorems proved in this file are known as Lagrange's theorem.

## Main definitions

- `H.index` : the index of `H : Subgroup G` as a natural number,
  and returns 0 if the index is infinite.
- `H.relIndex K` : the relative index of `H : Subgroup G` in `K : Subgroup G` as a natural number,
  and returns 0 if the relative index is infinite.

## Main results

- `card_mul_index` : `Nat.card H * H.index = Nat.card G`
- `index_mul_card` : `H.index * Nat.card H = Nat.card G`
- `index_dvd_card` : `H.index ∣ Nat.card G`
- `relIndex_mul_index` : If `H ≤ K`, then `H.relindex K * K.index = H.index`
- `index_dvd_of_le` : If `H ≤ K`, then `K.index ∣ H.index`
- `relIndex_mul_relIndex` : `relIndex` is multiplicative in towers
- `MulAction.index_stabilizer`: the index of the stabilizer is the cardinality of the orbit
-/

@[expose] public section

open scoped Pointwise

namespace Subgroup

open Function

variable {G G' : Type*} [Group G] [Group G'] (H K L : Subgroup G)

variable {H K L}

variable (H K L)

variable {H K}

variable (H K) {f : G →* G'}

@[to_additive card_ker_mul_card_range]
theorem card_ker_mul_card_range (f : G →* G') : Nat.card f.ker * Nat.card f.range = Nat.card G := by
  rw [← index_ker, card_mul_index]

@[to_additive card_ker_mul_card_of_surjective]
theorem card_ker_mul_card_of_surjective (hf : Surjective f) :
    Nat.card f.ker * Nat.card G' = Nat.card G := by
  rw [← card_ker_mul_card_range f, f.range_eq_top_of_surjective hf, card_top]

@[to_additive relIndex_mul_card]
theorem relIndex_mul_card : H.relIndex K * Nat.card (H ⊓ K :) = Nat.card K := by
  simpa [mul_comm] using relIndex_inf_mul_relIndex ⊥ H K

variable {H K L}

@[to_additive]
theorem index_inf : (H ⊓ K).index = H.relIndex K * K.index := by
  rw [← inf_relIndex_right, relIndex_mul_index inf_le_right]

section FiniteIndex

variable (H K)

end FiniteIndex

end Subgroup

section Pointwise

open scoped Pointwise

variable {G H : Type*} [Group H] (h : H)

-- NB: `to_additive` does not work to generate the second lemma from the first here, because it
-- would need to additivize `G`, but not `H`.

end Pointwise

namespace MulAction

variable (G : Type*) {X : Type*} [Group G] [MulAction G X] (x : X)

end MulAction

namespace MonoidHom

open Finset

variable {G M F : Type*} [Group G] [Fintype G] [Monoid M] [DecidableEq M]
  [FunLike F G M] [MonoidHomClass F G M]

end MonoidHom

namespace AddSubgroup
variable {G A : Type*} [Group G] [AddGroup A] [DistribMulAction G A]

end AddSubgroup
