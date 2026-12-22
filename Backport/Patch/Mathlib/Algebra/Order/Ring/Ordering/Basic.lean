/-
Copyright (c) 2024 Florent Schaffhauser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Schaffhauser, Artie Khovanov

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Algebra.Order.Ring.Ordering.Basic
public import Mathlib.Algebra.Order.Ring.Ordering.Defs
import Mathlib.Algebra.Field.IsField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.Order.Ring.Ordering.Defs
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Algebra.Ring.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Defs
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic

/- Declarations of `Mathlib.Algebra.Order.Ring.Ordering.Basic` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Ring orderings

We prove basic properties of (pre)orderings on rings.

## References

- [*An introduction to real algebra*, T.Y. Lam][lam_1984]
-/

@[expose] public section

namespace Subsemiring

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
        {P : Subsemiring R} {P' : Subsemiring S}

namespace IsPreordering


end IsPreordering

end CommRing

section Field

variable {F : Type*} [Field F] {P : Subsemiring F}

namespace IsPreordering

theorem inv_mem (hP : IsPreordering P) {a : F} (ha : a ∈ P) : a⁻¹ ∈ P := by
  by_cases h : a = 0
  · simp [h]
  · simpa [mul_inv_cancel_left₀ h] using mul_mem ha (hP.mul_self_mem a⁻¹)


theorem isPointed (hP : IsPreordering P) : P.IsPointed := by
  rw [isPointed_def]
  intro x hx hnx
  by_contra h
  exact IsPreordering.neg_one_notMem (S := P) hP (by simpa [h] using mul_mem hnx (hP.inv_mem hx))

end IsPreordering

end Field

end Subsemiring

/- Deprecated -/

variable {R : Type*} [CommRing R]

namespace RingPreordering

section mk'

variable {R : Type*} [CommRing R] {P : Set R} {add} {mul} {sq} {neg_one}

end mk'


namespace HasIdealSupport

end HasIdealSupport

section Field

variable {F : Type*} [Field F]

end Field

end RingPreordering
