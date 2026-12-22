/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Integers
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.CharP.Algebra
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
General lemmas about `ValuativeRel` that Mathlib does not yet provide.

* `TauCeti.ValuativeRel.not_vle_zero_of_isUnit` : If `f` is a unit, then `¬ f ≤ᵥ 0`.
* `Units.vle_inv_mul_iff_mul_vle` and `Units.inv_mul_vle_iff_vle_mul` : move a unit across a
  valuation comparison; `Units.one_vle_inv_mul_iff` and `Units.inv_mul_vle_one_iff` are their
  special cases with bound `1`.
* `TauCeti.natCast_ne_zero_of_isUnit` and `TauCeti.two_ne_zero_of_isUnit_two`: an integer
  that is a unit in the ring of integers is nonzero in the ambient ring.
* `TauCeti.valuativeExtension_self`: every valuative commutative semiring is a valuative extension
  of itself.
* `TauCeti.valuation_le_one_of_sub_sq_le_one`: if an integral element differs from a square by
  an integral element, then the square root is integral.
* `TauCeti.one_add_pow_ne_zero_of_valuation_lt_one`: a positive power of an element of valuation
  less than one cannot equal `-1`.
* `TauCeti.valueGroup_valuation_eq_top`: the `valueGroup` of the canonical valuation of any ring
  with a valuative relation is `⊤`.
* `TauCeti.valuation_lt_one_iff_mem_image_maximalIdeal`: in a field, the elements of valuation
  less than one are the image of the maximal ideal of the ring of integers.
* `TauCeti.natCast_eq_zero_iff_ringChar_eq_ringChar_residueField_and_dvd`: a positive integer
  vanishes in a field exactly when the field has the characteristic `p` of its residue field and
  `p` divides the integer.

`TauCeti.ValuativeRel.not_vle_zero_of_isUnit` is ported from the open Mathlib pull request
[leanprover-community/mathlib4#38009](https://github.com/leanprover-community/mathlib4/pull/38009);
this copy is deleted in favour of the Mathlib declaration once that pull request reaches the
pinned Mathlib.
-/

public section

section

variable {A : Type*} [Semiring A] [ValuativeRel A]

namespace TauCeti.ValuativeRel

/-- If `f` is a unit, then `¬ f ≤ᵥ 0`. -/
theorem not_vle_zero_of_isUnit {f : A} (hf : IsUnit f) : ¬ f ≤ᵥ (0 : A) := by
  obtain ⟨u, rfl⟩ := hf
  intro h
  simpa [Units.inv_mul, ValuativeRel.not_vle.mpr ValuativeRel.zero_vlt_one] using
    ValuativeRel.mul_vle_mul_right h ↑u⁻¹

end TauCeti.ValuativeRel

namespace Units

end Units

end

open ValuativeRel

namespace TauCeti

/-- A commutative semiring equipped with a valuative relation is a valuative extension of itself. -/
instance valuativeExtension_self (K : Type*) [CommSemiring K] [ValuativeRel K] :
    ValuativeExtension K K := ⟨by intro a b; simp⟩

variable {K : Type*} [Ring K] [ValuativeRel K]

/-- A natural number that is a unit in the integer ring is nonzero in the ambient ring. -/
theorem natCast_ne_zero_of_isUnit {n : ℕ}
    (hn : IsUnit (n : (valuation K).integer)) : (n : K) ≠ 0 := by
  have hunit : IsUnit (n : K) := by
    simpa only [map_natCast] using hn.map (Subring.subtype ((valuation K).integer))
  intro h
  exact ValuativeRel.not_vle_zero_of_isUnit hunit (by simp [h])

end TauCeti
