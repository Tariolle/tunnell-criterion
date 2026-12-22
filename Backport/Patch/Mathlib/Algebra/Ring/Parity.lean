/-
Copyright (c) 2022 Damiano Testa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Damiano Testa

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Nat.Cast.Commute
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod

/- Declarations of `Mathlib.Algebra.Ring.Parity` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Even and odd elements in rings

This file defines odd elements and proves some general facts about even and odd elements of rings.

As opposed to `Even`, `Odd` does not have a multiplicative counterpart.

## TODO

Try to generalize `Even` lemmas further. For example, there are still a few lemmas whose `Semiring`
assumptions I (DT) am not convinced are necessary. If that turns out to be true, they could be moved
to `Mathlib/Algebra/Group/Even.lean`.

## See also

`Mathlib/Algebra/Group/Even.lean` for the definition of even elements.
-/

@[expose] public section

variable {F α β : Type*}

section Monoid
variable [Monoid α] [HasDistribNeg α] {n : ℕ} {a : α}

end Monoid

section AddMonoidWithOne
variable [AddMonoidWithOne α]

end AddMonoidWithOne

section Distrib
variable [Add α] [Mul α] {a : α}

end Distrib

section Semiring
variable [Semiring α] [Semiring β] {a b : α} {n : ℕ}

end Semiring

section Ring
variable [Ring α]

end Ring

section Monoid
variable [Monoid α]

/-- If `a` is a unit, then it is a square if and only if its underlying element in the monoid is a
square. -/
@[to_additive (attr := simp) /-- If `a` is an additive unit, then it is even if and only if its
underlying element in the additive monoid is even. -/]
lemma Units.isSquare_coe_iff {a : αˣ} : IsSquare (a : α) ↔ IsSquare a :=
  ⟨fun ⟨b, hb⟩ ↦ ⟨(isUnit_mul_self_iff.mp <| hb ▸ a.isUnit).unit, Units.ext hb⟩,
    fun ⟨b, hb⟩ ↦ ⟨b.val, by simp [hb]⟩⟩

variable [HasDistribNeg α] {n : ℕ}

end Monoid

section Ring
variable [Ring α] {a b : α}

end Ring

namespace Nat
variable {m n : ℕ}

-- Here are examples of how `parity_simps` can be used with `Nat`.
end Nat

open Nat

namespace Function

namespace Involutive

variable {α : Type*} {f : α → α} {n : ℕ}

end Involutive
end Function

section DistribNeg

variable {R : Type*} [Monoid R] [HasDistribNeg R] {m n : ℕ}

end DistribNeg

section DivisionMonoid
variable [DivisionMonoid α] [HasDistribNeg α] {a : α} {n : ℤ}

end DivisionMonoid

section CharTwo

-- We state the following theorems in terms of the slightly more general `2 = 0` hypothesis.

variable {R : Type*} [AddMonoidWithOne R]

end CharTwo
