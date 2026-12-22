/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Order
public import Mathlib.Data.Finsupp.Multiset
public import TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum
public import Mathlib.Algebra.Order.Hom.Monoid
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic


/-!
This file records the monotonicity of the formal Weil-divisor degree maps with respect to the
coefficientwise order.  If `D ≤ E`, then the effective difference `E - D` has nonnegative
weighted degree whenever the weights are nonnegative, so `weightedDegree w D ≤ weightedDegree w E`.
With positive weights this becomes strict unless `D = E`, and equality of degrees under a
coefficientwise inequality forces equality of divisors.

These are the order-theoretic counterpart of the effective-divisor positivity API. No external
mathematics is vendored; the proofs reuse Tau Ceti's `WeilDivisor.Order` API and Mathlib's
ordered-additive-group lemmas.
-/

public section

namespace TauCeti

namespace AlgebraicGeometry

namespace WeilDivisor

variable {X : Type*}

/-! ### Weighted degree -/

/-- With nonnegative weights on the support of the difference, a coefficientwise increase does
not decrease weighted degree. -/
lemma weightedDegree_le_of_le_of_nonneg_on_support {w : X → ℤ} {D E : WeilDivisor X}
    (hDE : D ≤ E) (hw : ∀ x ∈ (E - D).support, 0 ≤ w x) :
    weightedDegree w D ≤ weightedDegree w E := by
  simpa only [map_sub, sub_nonneg] using weightedDegree_nonneg hw (sub_nonneg.mpr hDE)

/-- With nonnegative weights, weighted degree is monotone for the coefficientwise divisor
order. -/
lemma weightedDegree_le_of_le {w : X → ℤ} (hw : ∀ x, 0 ≤ w x) {D E : WeilDivisor X}
    (hDE : D ≤ E) : weightedDegree w D ≤ weightedDegree w E :=
  weightedDegree_le_of_le_of_nonneg_on_support hDE fun x _ => hw x

/-- With positive weights on the support of the difference, a proper coefficientwise increase
strictly increases weighted degree. -/
lemma weightedDegree_lt_of_le_of_ne_of_pos_on_support {w : X → ℤ} {D E : WeilDivisor X}
    (hDE : D ≤ E) (hne : D ≠ E) (hw : ∀ x ∈ (E - D).support, 0 < w x) :
    weightedDegree w D < weightedDegree w E := by
  simpa only [map_sub, sub_pos] using
    weightedDegree_pos_of_pos hw (sub_nonneg.mpr hDE) (sub_ne_zero.mpr hne.symm)

/-- With positive weights on the support of the difference, equality of weighted degrees under a
coefficientwise inequality forces equality of divisors. -/
lemma eq_of_le_of_weightedDegree_eq_of_pos_on_support {w : X → ℤ} {D E : WeilDivisor X}
    (hDE : D ≤ E) (hdeg : weightedDegree w D = weightedDegree w E)
    (hw : ∀ x ∈ (E - D).support, 0 < w x) : D = E := by
  by_contra hne
  exact (weightedDegree_lt_of_le_of_ne_of_pos_on_support hDE hne hw).ne hdeg

/-- With everywhere-positive weights, equality of weighted degrees under a coefficientwise
inequality forces equality of divisors. -/
lemma eq_of_le_of_weightedDegree_eq_of_pos {w : X → ℤ} (hw : ∀ x, 0 < w x)
    {D E : WeilDivisor X} (hDE : D ≤ E) (hdeg : weightedDegree w D = weightedDegree w E) :
    D = E :=
  eq_of_le_of_weightedDegree_eq_of_pos_on_support hDE hdeg fun x _ => hw x

/-! ### Unweighted degree -/

/-! ### Inclusion–exclusion at the level of degrees -/

namespace EffectiveDivisorOfDegree

variable {d e : ℕ}

end EffectiveDivisorOfDegree

end WeilDivisor

end AlgebraicGeometry

end TauCeti
