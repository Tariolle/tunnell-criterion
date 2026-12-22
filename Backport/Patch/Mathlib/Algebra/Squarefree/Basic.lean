/-
Copyright (c) 2020 Aaron Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Anderson

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic

/- Declarations of `Mathlib.Algebra.Squarefree.Basic` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Squarefree elements of monoids

An element of a monoid is squarefree when it is not divisible by any squares
except the squares of units.

Results about squarefree natural numbers are proved in `Data.Nat.Squarefree`.

## Main Definitions
- `Squarefree r` indicates that `r` is only divisible by `x * x` if `x` is a unit.

## Main Results
- `multiplicity.squarefree_iff_emultiplicity_le_one`: `x` is `Squarefree` iff for every `y`, either
  `emultiplicity y x ≤ 1` or `IsUnit y`.
- `UniqueFactorizationMonoid.squarefree_iff_nodup_factors`: A nonzero element `x` of a unique
  factorization monoid is squarefree iff `factors x` has no duplicate factors.

## Tags
squarefree, multiplicity
-/

@[expose] public section

variable {R : Type*}

section SquarefreeGcdOfSquarefree

variable {α : Type*} [CommMonoidWithZero α] [GCDMonoid α]

end SquarefreeGcdOfSquarefree

section Irreducible

variable [CommMonoidWithZero R] [WfDvdMonoid R]

end Irreducible

section IsRadical

section
variable [CommMonoidWithZero R] [DecompositionMonoid R]

end

variable [CommMonoidWithZero R] [IsCancelMulZero R] {x y p d : R}

namespace Squarefree

variable [DecompositionMonoid R]

end Squarefree

variable [DecompositionMonoid R]

end IsRadical

namespace UniqueFactorizationMonoid

variable [CommMonoidWithZero R] [UniqueFactorizationMonoid R]

/-- A nonzero square factor can be cancelled from a square. -/
theorem _root_.IsSquare.of_mul_right {x y : R} (hy : y ≠ 0) (h : IsSquare (x * y))
    (hy' : IsSquare y) : IsSquare x := by
  obtain ⟨c, rfl⟩ := hy'
  obtain ⟨d, hd⟩ := h
  obtain ⟨e, rfl⟩ : c ∣ d :=
    (pow_dvd_pow_iff_dvd two_ne_zero).mp ⟨x, by rw [pow_two, pow_two, ← hd, mul_comm]⟩
  exact ⟨e, mul_right_cancel₀ hy (by rw [hd]; simp [mul_comm, mul_left_comm])⟩

end UniqueFactorizationMonoid

namespace Int

end Int
