/-
Copyright (c) 2020 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Buzzard, Johan Commelin, Patrick Massot, Filippo A. E. Nuccio

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Range
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Order.Ring.Basic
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

/- Declarations of `Mathlib.RingTheory.Valuation.Basic` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# The basics of valuation theory.

The basic theory of valuations (non-archimedean norms) on a commutative ring,
following T. Wedhorn's unpublished notes “Adic Spaces” ([wedhorn_adic]).

The definition of a valuation we use here is Definition 1.22 of [wedhorn_adic].
A valuation on a ring `R` is a monoid homomorphism `v` to a linearly ordered
commutative monoid with zero, that in addition satisfies the following two axioms:
* `v 0 = 0`
* `∀ x y, v (x + y) ≤ max (v x) (v y)`

`Valuation R Γ₀` is the type of valuations `R → Γ₀`, with a coercion to the underlying
function. If `v` is a valuation from `R` to `Γ₀` then the induced group
homomorphism `Units(R) → Γ₀` is called `unit_map v`.

The equivalence "relation" `IsEquiv v₁ v₂ : Prop` defined in 1.27 of [wedhorn_adic] is not strictly
speaking a relation, because `v₁ : Valuation R Γ₁` and `v₂ : Valuation R Γ₂` might
not have the same type. This corresponds in ZFC to the set-theoretic difficulty
that the class of all valuations (as `Γ₀` varies) on a ring `R` is not a set.
The "relation" is however reflexive, symmetric and transitive in the obvious
sense. Note that we use 1.27(iii) of [wedhorn_adic] as the definition of equivalence.

## Main definitions

* `Valuation R Γ₀`, the type of valuations on `R` with values in `Γ₀`
* `Valuation.IsNontrivial` is the class of non-trivial valuations, namely those for which there
  is an element in the ring whose valuation is `≠ 0` and `≠ 1`.
* `Valuation.IsEquiv`, the heterogeneous equivalence relation on valuations
* `Valuation.supp`, the support of a valuation
* `orderMonoidIso` is the ordered isomorphism between the `valueGroup`'s of two
  equivalent valuations.
* `orderMonoidIso₀` is the ordered isomorphism between the `ValueGroup₀`'s of two
  equivalent valuations.

* `AddValuation R Γ₀`, the type of additive valuations on `R` with values in a
  linearly ordered additive commutative group with a top element, `Γ₀`.

## Implementation Details

`AddValuation R Γ₀` is implemented as `Valuation R (Multiplicative Γ₀)ᵒᵈ`.

## Notation

In the `WithZero` locale, `Mᵐ⁰` is a shorthand for `WithZero (Multiplicative M)`.

## TODO

If ever someone extends `Valuation`, we should fully comply with `DFunLike` by migrating the
boilerplate lemmas to `ValuationClass`.
-/

@[expose] public section

open Function Ideal

noncomputable section

variable {K F R : Type*} [DivisionRing K]

section

variable (F R) (Γ₀ : Type*) [LinearOrderedCommMonoidWithZero Γ₀] [Ring R]

export ValuationClass (map_add_le_max)

end

namespace Valuation

variable {Γ₀ : Type*} {Γ'₀ : Type*} {Γ''₀ : Type*}

section Basic

variable [Ring R]

section Monoid

variable [LinearOrderedCommMonoidWithZero Γ₀] [LinearOrderedCommMonoidWithZero Γ'₀]
  [LinearOrderedCommMonoidWithZero Γ''₀]

attribute [coe] toMonoidWithZeroHom

variable (v : Valuation R Γ₀)

-- `simp`-normal form is `map_add'`

-- The following definition is not an instance, because we have more than one `v` on a given `R`.
-- In addition, type class inference would not be able to infer `v`.

variable {x y : R}

theorem exists_map_eq_of_map_sum_eq_zero {ι : Type*} {s : Finset ι} {f : ι → R}
    {k : ι} (hk : k ∈ s) (hs : v (f k) ≠ 0) (h : v (∑ i ∈ s, f i) = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v (f i) ≠ 0 ∧ v (f j) ≠ 0 ∧ v (f i) = v (f j) := by
  classical
  by_contra! hne
  obtain ⟨c, hck, hc⟩ := Finset.exists_max_image s (fun i => v (f i)) ⟨k, hk⟩
  have hvc : 0 < v (f c) := hs.pos.trans_le (hc k hk)
  apply hvc.ne
  rw [← h]
  refine map_sum_eq_of_lt v hck fun i hi => ?_
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
  by_cases hfi : v (f i) = 0
  · rwa [hfi]
  · exact lt_of_le_of_ne (hc i hi.1) (hne i hi.1 c hck hi.2 hfi hvc.ne')

section One

variable [Nontrivial R] [NoZeroDivisors R] [DecidablePred fun x : R ↦ x = 0]

end One

end Monoid

section Group

variable [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀) {x y : R}

open MonoidWithZeroHom MonoidWithZeroHom.ValueGroup₀

end Group

end Basic

section IsNontrivial

variable [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀)

instance {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation R Γ₀}
    [hv : v.IsNontrivial] : Nontrivial v.valueMonoid := by
  obtain ⟨x, h0, h1⟩ := hv.exists_val_nontrivial
  rw [Submonoid.nontrivial_iff_exists_ne_one]
  use (Units.mk0 (v x) h0), v.mem_valueMonoid (Set.mem_range_self x)
  simpa [Units.ext_iff]

instance {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation R Γ₀}
    [hv : v.IsNontrivial] : Nontrivial (MonoidWithZeroHom.ofClass v).valueGroup := by
  obtain ⟨x, h0, h1⟩ := hv.exists_val_nontrivial
  rw [Subgroup.nontrivial_iff_exists_ne_one]
  use (Units.mk0 (v x) h0), v.mem_valueGroup (Set.mem_range_self x)
  simpa [Units.ext_iff]

section Field

variable {K : Type*} [DivisionRing K] {w : Valuation K Γ₀}

end Field

end IsNontrivial

section IsTrivialOn

variable [LinearOrderedCommMonoidWithZero Γ₀]

variable {B : Type*} {A : Type*} [CommSemiring A] [Ring B] [Algebra A B] (v : Valuation B Γ₀)
  [v.IsTrivialOn A]

end IsTrivialOn

namespace IsEquiv

variable [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] [LinearOrderedCommMonoidWithZero Γ'₀]
  [LinearOrderedCommMonoidWithZero Γ''₀]
  {v : Valuation R Γ₀} {v₁ : Valuation R Γ₀} {v₂ : Valuation R Γ'₀} {v₃ : Valuation R Γ''₀}

end IsEquiv

section LinearOrderedCommMonoidWithZero

variable [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] [LinearOrderedCommMonoidWithZero Γ'₀]
  {v : Valuation R Γ₀} {v' : Valuation R Γ'₀}

end LinearOrderedCommMonoidWithZero

section LinearOrderedCommGroupWithZero

variable [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ'₀]
  [LinearOrderedCommGroupWithZero Γ''₀]

section Ring

variable [Ring R] {v : Valuation R Γ₀} {w : Valuation R Γ'₀} {u : Valuation R Γ''₀}

namespace IsEquiv

open MonoidWithZeroHom MonoidWithZeroHom.valueGroup MonoidWithZeroHom.ValueGroup₀

/-- The isomorphism between the `ValueGroup₀`'s of two equivalent valuations. -/
noncomputable def orderMonoidIso₀ (h : v.IsEquiv w) :
    ValueGroup₀ (.ofClass v) ≃*o ValueGroup₀ (.ofClass w) := h.orderMonoidIso -- port

@[simp]
theorem orderMonoidIso₀_spec (h : v.IsEquiv w) (a : R) :
    h.orderMonoidIso₀ (v.restrict a) = w.restrict a :=
  orderMonoidIso_spec h a -- port: `orderMonoidIso₀` is d13f23b7's `orderMonoidIso`

-- port: `orderMonoidIso₀_coe` dropped (d13f23b7 has no `orderMonoidIso` without zero)

end IsEquiv

end Ring

section DivisionRing

variable {v : Valuation K Γ₀} {v' : Valuation K Γ'₀}

end DivisionRing

end LinearOrderedCommGroupWithZero

section Supp

variable [CommRing R] [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀)

end Supp

end Valuation

section AddMonoid

variable (R) [Ring R] (Γ₀ : Type*) [LinearOrderedAddCommMonoidWithTop Γ₀]

end AddMonoid

namespace AddValuation

variable {Γ₀ : Type*} {Γ'₀ : Type*}

section Basic

section Monoid
variable [Ring R] [LinearOrderedAddCommMonoidWithTop Γ₀] [LinearOrderedAddCommMonoidWithTop Γ'₀]
  (v : AddValuation R Γ₀)

section

variable (f : R → Γ₀) (h0 : f 0 = ⊤) (h1 : f 1 = 0)
variable (hadd : ∀ x y, min (f x) (f y) ≤ f (x + y)) (hmul : ∀ x y, f (x * y) = f x + f y)

variable {h0} {h1} {hadd} {hmul} {r : R}

end

-- `simp`-normal form is `map_add'`

-- The following definition is not an instance, because we have more than one `v` on a given `R`.
-- In addition, type class inference would not be able to infer `v`.

variable {x y : R}

end Monoid

section Group

variable [LinearOrderedAddCommGroupWithTop Γ₀] [Ring R] (v : AddValuation R Γ₀) {x y : R}

end Group

end Basic

namespace IsEquiv

variable [LinearOrderedAddCommMonoidWithTop Γ₀] [LinearOrderedAddCommMonoidWithTop Γ'₀]
  [Ring R]
  {Γ''₀ : Type*} [LinearOrderedAddCommMonoidWithTop Γ''₀]
  {v : AddValuation R Γ₀} {v₁ : AddValuation R Γ₀}
  {v₂ : AddValuation R Γ'₀} {v₃ : AddValuation R Γ''₀}

end IsEquiv

section Supp

variable [LinearOrderedAddCommMonoidWithTop Γ₀] [CommRing R] (v : AddValuation R Γ₀)

end Supp

end AddValuation

namespace Valuation

variable {K Γ₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀]

/- TODO: Once `MonoidHom.mrange` is refactored from taking a `MonoidHomClass` argument to a
`MonoidHom` (see the discussion at https://leanprover.zulipchat.com/#narrow/channel/
287929-mathlib4/topic/Mathlib.27s.20morphism.20hierarchy), this instance can be removed. -/

/- TODO: Once `MonoidHom.mrange` is refactored from taking a `MonoidHomClass` argument to a
`MonoidHom` (see the discussion at https://leanprover.zulipchat.com/#narrow/channel/
287929-mathlib4/topic/Mathlib.27s.20morphism.20hierarchy), this instance can be removed. -/

end Valuation
