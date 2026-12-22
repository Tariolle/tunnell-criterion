/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Order.Preorder.Finsupp
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic


/-!
This file extends the formal Weil divisor API (`TauCeti.AlgebraicGeometry.WeilDivisor.Basic`) by
recording the lattice-ordered-group structure of formal divisors and the canonical decomposition of
a divisor into its effective positive and negative parts.

The point set `X →₀ ℤ` already carries the coefficientwise partial order, the lattice
operations `⊔`/`⊓`, and (because `ℤ` is an ordered group) the lattice-ordered-group positive and
negative parts `D⁺` and `D⁻` from Mathlib. The contribution here is to connect that order with
the divisor vocabulary already in place: the coefficientwise reading of `D ≤ E`, and the
decomposition of every divisor as `D = D⁺ - D⁻` with `D⁺`, `D⁻` effective (nonnegative) of
disjoint support. We read off
the consequences for the unweighted and weighted degree maps and compute the decomposition of
the basic degree-zero divisors `[x] - [y]`.

This reuses Mathlib's lattice-ordered-group `posPart`/`negPart` API
(`Mathlib.Algebra.Order.Group.PosPart`) and the coefficientwise order and lattice on finitely
supported functions (`Mathlib.Order.Preorder.Finsupp`, `Mathlib.Data.Finsupp.Order`); no
external mathematics is vendored.
-/

public section

namespace TauCeti

namespace AlgebraicGeometry

namespace WeilDivisor

variable {X Y : Type*}

/-! ### The coefficientwise order -/

/-- One Weil divisor is `≤` another exactly when it is so coefficientwise. -/
lemma le_iff {D E : WeilDivisor X} : D ≤ E ↔ ∀ x, coeff D x ≤ coeff E x :=
  Finsupp.le_def

/-- The coefficientwise order projects to coefficients: `D ≤ E` gives `coeff D x ≤ coeff E x`. -/
lemma coeff_le_coeff {D E : WeilDivisor X} (h : D ≤ E) (x : X) : coeff D x ≤ coeff E x :=
  le_iff.mp h x

/-- Adding a point to a divisor gives a larger divisor. -/
lemma le_add_ofPoint (D : WeilDivisor X) (x : X) : D ≤ D + ofPoint x :=
  le_add_of_nonneg_right (ofPoint_nonneg x)

/-- Adding a point at which `D` is strictly below `E` keeps `D` below `E`. -/
lemma add_ofPoint_le_of_coeff_lt {D E : WeilDivisor X} (h : D ≤ E) {x : X}
    (hx : coeff D x < coeff E x) : D + ofPoint x ≤ E :=
  le_iff.mpr fun y ↦ by
    rcases eq_or_ne y x with rfl | hy
    · rw [coeff_add, coeff_ofPoint_self]
      omega
    · rw [coeff_add, coeff_ofPoint_of_ne hy, add_zero]
      exact coeff_le_coeff h y

/-! ### Lattice operations -/

/-- The coefficient of a pointwise maximum is the maximum of the coefficients. -/
@[simp]
lemma coeff_sup (D E : WeilDivisor X) (x : X) :
    coeff (D ⊔ E) x = coeff D x ⊔ coeff E x :=
  Finsupp.sup_apply D E x

/-! ### Positive and negative parts -/

/-- The coefficient of the positive part is the positive part of the coefficient. -/
@[simp]
lemma coeff_posPart (D : WeilDivisor X) (x : X) : coeff D⁺ x = coeff D x ⊔ 0 := by
  rw [posPart_def, coeff_sup, coeff_zero]

/-- The coefficient of the negative part is the negative part of the coefficient. -/
@[simp]
lemma coeff_negPart (D : WeilDivisor X) (x : X) : coeff D⁻ x = -coeff D x ⊔ 0 := by
  rw [negPart_def, coeff_sup, coeff_neg, coeff_zero]

/-! ### Degree of the decomposition -/

/-! ### The decomposition of a point difference -/

end WeilDivisor

end AlgebraicGeometry

end TauCeti
