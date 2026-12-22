/-
Copyright (c) 2026 Daniel Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Morrison, Antoine Chambert-Loir

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Data.Set.PowersetCard
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.ENat.Lattice
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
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

/- Declarations of `Mathlib.Data.Set.PowersetCard` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-! # Combinations

Combinations in a type are finite subsets of given cardinality.

* `Set.powersetCard α n` is the set of all `Finset α` with cardinality `n`.
  The name is chosen in relation with `Finset.powersetCard` which corresponds to
  the analogous structure for subsets of given cardinality of a given `Finset`, as a `Finset`.

* `Set.powersetCard.card` proves that the `Nat.card`-cardinality
  of this set is equal to `(Nat.card α).choose n`.
-/

@[expose] public section

variable (α : Type*)

variable {α} {n : ℕ}

namespace Set.powersetCard

open Finset Set Function

theorem nonempty_iff : Nonempty (Set.powersetCard α n) ↔ n ≤ ENat.card α := by
  refine ⟨fun ⟨s⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [← card_eq s, ← encard_coe_eq_coe_finsetCard]
    exact encard_le_card
  · obtain ⟨t, -, ht⟩ := exists_subset_encard_eq (s := Set.univ) (k := n) (by simpa)
    exact ⟨⟨(finite_of_encard_eq_coe ht).toFinset, by
      rwa [mem_iff, ← ENat.natCast_inj, ← Set.Finite.encard_eq_coe_toFinset_card]⟩⟩

section map

variable (n) {β : Type*}

end map

section of

variable (n) (β : Type*)

end of

section compl

variable [DecidableEq α] [Fintype α] {m : ℕ} (hm : m + n = Fintype.card α)

variable {hm}

variable (hm) in
lemma disjoint_iff_eq_compl {s : powersetCard α m} {t : powersetCard α n} :
    Disjoint s.val t.val ↔ s = powersetCard.compl hm t := by
  rw [powersetCard.eq_iff_subset, powersetCard.coe_compl, Finset.subset_compl_iff_disjoint_right]

end compl

section disjUnion

variable {m : ℕ} {s : powersetCard α m} {t : powersetCard α n} (hst : Disjoint s.val t.val)

variable {hst}

end disjUnion

variable (α n)

variable {α n}

end Set.powersetCard
