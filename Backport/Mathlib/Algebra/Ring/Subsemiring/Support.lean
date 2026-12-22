/-
Copyright (c) 2026 Artie Khovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artie Khovanov

Backported from Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 (used by TauCeti 0ebf08ec).
-/
module

public import Mathlib.Algebra.Group.Submonoid.Support
public import Mathlib.Algebra.Ring.SumsOfSquares
public import Mathlib.RingTheory.Ideal.Defs
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic

/-!
# Supports of subsemirings

Let `R` be a ring, and let `S` be a subsemiring of `R`.
If `S` generates `R` as a subring, then the support of `S` forms an ideal.

## Main definitions

* `Subsemiring.supportIdeal`: the support of a subsemiring, as an ideal.
-/

public section

section Ring

variable {R : Type*} [Ring R] {S : Subsemiring R}

namespace Subsemiring

theorem mem_support {x : R} : x ∈ S.support ↔ x ∈ S ∧ -x ∈ S := by simp

theorem isPointed_def : S.IsPointed ↔ ∀ {x}, x ∈ S → -x ∈ S → x = 0 := by
  simp [AddSubmonoid.IsPointed]

theorem isSpanning_def : S.IsSpanning ↔ ∀ a, a ∈ S ∨ -a ∈ S := by simp [AddSubmonoid.IsSpanning]

/--
The support `S ∩ -S` of a subsemiring `S`, as an ideal.
We restrict to subsemirings that span the whole ring as subrings
because the support of a subsemiring does not form an ideal in general.
-/
@[expose, simps!]
def supportIdeal (hS : S.IsSpanning) : Ideal R where
  __ : AddSubgroup R := S.toAddSubmonoid.support
  smul_mem' x a ha := by
    have {x y} (hx : -x ∈ S) (hy : -y ∈ S) : x * y ∈ S := by simpa using mul_mem hx hy
    simp_all [isSpanning_def]
    grind [mul_mem, neg_mul_mem, mul_neg_mem]

@[simp] theorem mem_supportIdeal {S : Subsemiring R} (hS : S.IsSpanning) {x : R} :
    x ∈ S.supportIdeal hS ↔ x ∈ S.support := .rfl

@[simp] theorem supportIdeal_toAddSubgroup {S : Subsemiring R} (hS : S.IsSpanning) :
    (S.supportIdeal hS).toAddSubgroup = S.support := rfl

end Subsemiring

end Ring

section CommRing

variable {R : Type*} [CommRing R] (S : Subsemiring R)

theorem AddSubmonoid.IsSpanning.mem_of_isSquare (hS : S.IsSpanning) {x : R} :
    IsSquare x → x ∈ S := by
  rintro ⟨a, rfl⟩
  rcases Subsemiring.isSpanning_def.mp hS a with ha | ha
  · exact mul_mem ha ha
  · simpa using mul_mem ha ha


theorem AddSubmonoid.IsSpanning.sumSq_le (hS : S.IsSpanning) : .sumSq R ≤ S := by
  rw [← Subsemiring.closure_isSquare, Subsemiring.closure_le]
  exact fun _ ↦ hS.mem_of_isSquare

theorem AddSubmonoid.IsSpanning.mem_of_isSumSq (hS : S.IsSpanning)
    {x : R} (hx : IsSumSq x) : x ∈ S := by
  exact AddSubmonoid.IsSpanning.sumSq_le S hS (Subsemiring.mem_sumSq.mpr hx)


end CommRing
