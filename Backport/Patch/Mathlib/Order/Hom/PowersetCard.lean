/-
Copyright (c) 2026 Daniel Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel Morrison

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Order.Hom.PowersetCard
public import Mathlib.Data.Set.PowersetCard
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Equiv.Fin.Basic
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.Order.Hom.MonoidWithZero
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Set.PowersetCard
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite

/- Declarations of `Mathlib.Order.Hom.PowersetCard` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Finite sets of an ordered type

This file defines the isomorphism between ordered embeddings into a linearly ordered type and
the finite sets of that type.

## Definitions

* `ofFinEmbEquiv` is the equivalence between `Fin n ↪o I` and `Set.powersetCard I n` when `I` is
  a linearly ordered type.
-/

@[expose] public noncomputable section

open Finset Function Set

namespace Set.powersetCard

section order

variable {n : ℕ} {I : Type*} [LinearOrder I]

/-- A subset `s` of a linearly-ordered finite type `I`, determines a permutation of `I` by moving
all these terms of `s` to the front. This is the sign of that permutation. -/
protected def sign [Fintype I] (s : powersetCard I n) : ℤˣ :=
  have : ∃ m, n + m = Fintype.card I :=
    Nat.le.dest <| by simpa using powersetCard.nonempty_iff.mp ⟨s⟩
  letI t := (powersetCard.compl this.choose_spec).symm s
  have H : Disjoint s.val t.val := by
    rw [powersetCard.disjoint_iff_eq_compl, Equiv.apply_symm_apply]
    exact this.choose_spec
  (powersetCard.permOfDisjoint (s := s) (t := t) H).sign

lemma sign_eq_permOfDisjoint_sign [Fintype I] {m : ℕ} (hkl : n + m = Fintype.card I)
    (s : powersetCard I n) (t : powersetCard I m) (hst : Disjoint s.val t.val) :
    powersetCard.sign s = (powersetCard.permOfDisjoint hst).sign := by
  have h : ∃ m, n + m = Fintype.card I :=
    Nat.le.dest <| by simpa using powersetCard.nonempty_iff.mp ⟨s⟩
  obtain rfl : m = h.choose := by have := h.choose_spec; lia
  obtain rfl : t = (powersetCard.compl h.choose_spec).symm s :=
    (Equiv.eq_symm_apply _).mpr ((powersetCard.disjoint_iff_eq_compl h.choose_spec).mp hst).symm
  rfl

end order

end Set.powersetCard
