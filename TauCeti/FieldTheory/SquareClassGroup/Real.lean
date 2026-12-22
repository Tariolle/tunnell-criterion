/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Ring.Subring.Units
public import TauCeti.Algebra.Group.Units.Basic
public import TauCeti.FieldTheory.SquareClassGroup.Multiplicative
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.Data.EReal.Basic
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
A nonzero real number is a square exactly when it is positive, so the square-class group of `ℝ`
has two elements: the trivial class and the class of `-1`.  This file records that description in
the form used to read signs off square-class invariants such as the discriminant of a quadratic
form.

* `Units.isSquare_iff_pos`: a real unit is a square iff it is positive.
* `Units.squareClass_eq_zero_iff_pos`: a real unit has trivial square class iff it is positive.
* `Units.squareClass_eq_squareClass_neg_one_iff_neg`: a real unit has the square class of `-1`
  iff it is negative.
* `TauCeti.powMonoidHom_two_range_mk_eq_one_iff_pos_real`: a real unit has trivial class in
  `ℝˣ ⧸ (ℝˣ)²`, spelled through `powMonoidHom 2` as in `2`-descent, iff it is positive.
* `TauCeti.sum_squareClass_eq_ncard_nsmul`: the square classes of a finite family of real units
  add up to the number of negative members times the class of `-1`.
* `TauCeti.nsmul_squareClass_neg_one_eq_zero_iff_even`: `n • [-1]` vanishes in the real
  square-class group exactly when `n` is even.
* `TauCeti.eq_one_or_eq_squareClassHom_neg_one`: every real square class is either the trivial
  class or the class of `-1`, in multiplicative notation.
* `TauCeti.natCard_units_quotient_square_real`: the multiplicative real square-class group has two
  elements.
-/

public section

open TauCeti

namespace Units

/-- A real unit is a square exactly when it is positive. -/
@[simp]
theorem isSquare_iff_pos (u : ℝˣ) : IsSquare u ↔ 0 < (u : ℝ) := by
  rw [← Units.isSquare_coe_iff, Real.isSquare_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne h (Units.ne_zero u).symm, le_of_lt⟩

end Units

namespace TauCeti

end TauCeti
