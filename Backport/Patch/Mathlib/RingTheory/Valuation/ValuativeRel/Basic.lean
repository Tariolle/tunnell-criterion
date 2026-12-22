/-
Copyright (c) 2025 Adam Topaz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Liu, Adam Topaz

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Tactic.Continuity
public import Backport.Patch.Mathlib.Algebra.Algebra.Hom
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.Algebra.Order.Hom.MonoidWithZero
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
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic

/- Declarations of `Mathlib.RingTheory.Valuation.ValuativeRel.Basic` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Valuative Relations

In this file we introduce a class called `ValuativeRel R` for a ring `R`.
This bundles a relation `vle : R → R → Prop` on `R` which mimics a
preorder on `R` arising from a valuation.
We introduce the notation `x ≤ᵥ y` for this relation.

Recall that the equivalence class of a valuation is *completely* characterized by
such a preorder. Thus, we can think of `ValuativeRel R` as a way of
saying that `R` is endowed with an equivalence class of valuations.

## Main Definitions

- `ValuativeRel R` endows a semiring `R` with a relation "arising from a valuation". When `R` is a
  ring, this is equivalent to fixing an equivalence class of valuations on `R`.
  Use the notation `x ≤ᵥ y` for this relation.
- `ValuativeRel.valuation R` is the "canonical" valuation associated to `ValuativeRel R`,
  taking values in `ValuativeRel.ValueGroupWithZero R`.
- Given a valuation `v` on `R` and an instance `[ValuativeRel R]`, writing `[v.Compatible]`
  ensures that the relation `x ≤ᵥ y` is equivalent to `v x ≤ v y`. Note that
  it is possible to have `[v.Compatible]` and `[w.Compatible]` for two different valuations on `R`.
- Given `[ValuativeRel A]`, `[ValuativeRel B]` and `[Algebra A B]`, the class
  `[ValuativeExtension A B]` ensures that the algebra map `A → B` is compatible with the valuations
  on `A` and `B`. For example, this can be used to talk about extensions of valued fields.

## Remark

The last two axioms in `ValuativeRel`, namely `vle_mul_cancel` and `not_vle_one_zero`, are
used to ensure that we have a well-behaved valuation taking values in a *value group* (with zero).
In principle, it should be possible to drop these two axioms and obtain a value monoid,
however, such a value monoid would not necessarily embed into an ordered abelian group with zero.
Similarly, without these axioms, the support of the valuation need not be a prime ideal.
We have thus opted to include these two axioms and obtain a `ValueGroupWithZero` associated to
a `ValuativeRel` in order to best align with the literature about valuations on commutative rings.

Future work could refactor `ValuativeRel` by dropping the `vle_mul_cancel` and `not_vle_one_zero`
axioms, opting to make these mixins instead.

## Projects

The `ValuativeRel` class should eventually replace the existing `Valued` typeclass.
Once such a refactor happens, `ValuativeRel` could be renamed to `Valued`.

## TODO
Split this file. For instance, the universal properties of `ValueGroupWithZero` and definition of
`IsRankLeOne` could be separated out.
-/

@[expose] public section

noncomputable section

namespace Valuation

variable {R Γ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ]
  (v : Valuation R Γ)

end Valuation

namespace ValuativeRel

variable {R : Type*} [Semiring R] [ValuativeRel R] {x x' y y' z : R}

section Valuation

variable {R : Type*} [Ring R] [ValuativeRel R] {x : R}

variable {Γ₁ Γ₂ : Type*} [LinearOrderedCommMonoidWithZero Γ₁] [LinearOrderedCommMonoidWithZero Γ₂]
  (v₁ : Valuation R Γ₁) (v₂ : Valuation R Γ₂) [v₁.Compatible]

variable {v₁ v₂} in
lemma _root_.Valuation.IsEquiv.compatible (h : v₁.IsEquiv v₂) : v₂.Compatible where
  vle_iff_le x y := by
    rw [Valuation.Compatible.vle_iff_le (v := v₁), h]

end Valuation

end ValuativeRel

namespace Valuation

open ValuativeRel

variable {R : Type*} [Ring R] [ValuativeRel R]
variable {Γ₀ : Type*} [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀) [v.Compatible]
variable {x y : R}

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀) [v.Compatible]

/-- The restriction of a compatible valuation to its image group is compatible. -/
instance restrict_compatible : v.restrict.Compatible where
  vle_iff_le x y := by rw [v.vle_iff_le, restrict_le_iff]

lemma lt_div_iff_mul_vlt {z : R} (hz : 0 <ᵥ z) : v x < v y / v z ↔ x * z <ᵥ y := by
  rw [lt_div_iff₀ (v.apply_posSubmonoid_pos ⟨z, hz⟩), ← map_mul, v.vlt_iff_lt]

end Valuation

namespace ValuativeRel

variable {R : Type*} [Semiring R] [ValuativeRel R]

section Ring

variable {R : Type*} [Ring R] [ValuativeRel R] {a b c d : R}

end Ring

section DivisionRing

variable {K : Type*} [DivisionRing K] [ValuativeRel K] {a b c x : K}

end DivisionRing

section Valuation

variable {R : Type*} [Ring R] [ValuativeRel R]

-- See `exists_valuation_div_valuation_eq` for the version that works for all rings.

end Valuation

variable {R Γ : Type*} [Ring R] [ValuativeRel R] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation R Γ)

open MonoidWithZeroHom ValueGroup₀

namespace ValueGroupWithZero

end ValueGroupWithZero

open ValueGroupWithZero

end ValuativeRel

namespace ValuativeExtension

open ValuativeRel ValueGroupWithZero MonoidWithZeroHom ValueGroup₀

variable {A B : Type*}

section Semiring

variable [CommSemiring A] [Semiring B] [ValuativeRel A] [ValuativeRel B]
  [Algebra A B] [ValuativeExtension A B]

attribute [simp] vle_iff_vle

end Semiring

section Ring

variable [CommRing A] [Ring B] [ValuativeRel A] [ValuativeRel B]
  [Algebra A B] [ValuativeExtension A B]

end Ring

end ValuativeExtension

namespace ValuativeRel

variable {R : Type*} [Semiring R] [ValuativeRel R]

end ValuativeRel
