/-
Copyright (c) 2024 Florent Schaffhauser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Schaffhauser, Artie Khovanov

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Algebra.Order.Ring.Ordering.Defs
public import Backport.Mathlib.Algebra.Ring.Subsemiring.Support
public import Mathlib.RingTheory.Ideal.Prime
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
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

/- Declarations of `Mathlib.Algebra.Order.Ring.Ordering.Defs` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Ring orderings

Let `R` be a commutative ring. We define orderings and preorderings on `R`
as predicates on `Subsemiring R`.

## Definitions

* `IsOrdering`: an ordering is a subsemiring `O` such that `O ∪ -O = R` and
the support `O ∩ -O` of `O` forms a prime ideal.
* `IsPreordering`: a preordering is a subsemiring that contains all squares, but not `-1`.

All orderings are preorderings.

## References

- [*An introduction to real algebra*, T.Y. Lam][lam_1984]
-/

@[expose] public section

open scoped Pointwise

namespace Subsemiring

variable {R : Type*} [CommRing R] {S : Subsemiring R}

/--
An ordering `O` on a ring `R` is a subsemiring of `R` such that `O ∪ -O = R` and
the support `O ∩ -O` of `O` forms a prime ideal.
-/
structure IsOrdering (S : Subsemiring R) : Prop where
  isSpanning : S.IsSpanning
  support_ne_top : S.support ≠ ⊤
  mem_support_or_mem_support :
    ∀ {x y : R}, x * y ∈ S.support →
      x ∈ S.support ∨ y ∈ S.support

theorem IsOrdering.isPrime_supportIdeal (hS : S.IsOrdering) :
    (S.supportIdeal hS.isSpanning).IsPrime where
  ne_top' := by
    apply_fun Submodule.toAddSubgroup
    simpa using hS.support_ne_top
  mem_or_mem' := hS.mem_support_or_mem_support

theorem IsOrdering.of_isPrime_supportIdeal (hS : S.IsSpanning)
    (hS₂ : (S.supportIdeal hS).IsPrime) : S.IsOrdering where
  isSpanning := hS
  support_ne_top := by simpa [← Submodule.toAddSubgroup_inj] using hS₂.ne_top
  mem_support_or_mem_support := hS₂.mem_or_mem

/-- A preordering on a ring `R` is a subsemiring of `R` that contains all squares, but not `-1`. -/
structure IsPreordering (S : Subsemiring R) : Prop where
  mem_of_isSquare (S) {x} (hx : IsSquare x) : x ∈ S
  neg_one_notMem (S) : -1 ∉ S


namespace IsPreordering

@[simp]
protected theorem mul_self_mem (hS : IsPreordering S) (x : R) : x * x ∈ S := by
  exact hS.mem_of_isSquare (S := S) (IsSquare.mul_self x)

@[simp]
protected theorem pow_two_mem (hS : IsPreordering S) (x : R) : x ^ 2 ∈ S := by
  simpa [pow_two] using hS.mul_self_mem x


theorem of_sumSq_le (hS : .sumSq R ≤ S) (h : -1 ∉ S) : IsPreordering S where
  mem_of_isSquare hx := hS (Subsemiring.mem_sumSq.mpr hx.isSumSq)
  neg_one_notMem := h

theorem of_isSpanning (hS : S.IsSpanning) (h : S ≠ ⊤) : S.IsPreordering :=
  .of_sumSq_le hS.sumSq_le <| by
    contrapose h
    rw [eq_top_iff]
    intro x _
    rcases (isSpanning_def.mp hS) x with hx | hx
    · simpa using hx
    · simpa using mul_mem h hx

end IsPreordering

/-- An ordering is a preordering. -/
theorem IsOrdering.isPreordering (hS : S.IsOrdering) :
    S.IsPreordering := .of_isSpanning hS.isSpanning <| fun hc ↦ by
  apply hS.isPrime_supportIdeal.ne_top
  rw [Ideal.eq_top_iff_one]
  simp [hc]

end Subsemiring

/- Deprecated -/

variable (R : Type*) [CommRing R]

namespace RingPreordering

variable {R}


/-!
#### Support
-/


export HasIdealSupport (smul_mem_support)


end RingPreordering
