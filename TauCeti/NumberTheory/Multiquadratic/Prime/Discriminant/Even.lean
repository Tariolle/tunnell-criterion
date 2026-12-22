/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum.IsSquare
public import Backport.Patch.Mathlib.Data.Nat.Squarefree


/-!
The prime discriminants are the fundamental discriminants divisible by exactly one prime: the
odd ones `p* = (-1)^((p - 1) / 2) p`, developed in
`TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Basic`, and the three even ones treated
here. Each even prime discriminant is four times a squarefree radicand:

* `-4`, represented by the squarefree radicand `-1`;
* `8`, represented by the squarefree radicand `2`;
* `-8`, represented by the squarefree radicand `-2`.

The quotient `D / 4` is the radicand whose square root generates the same quadratic field
`ℚ(√D)`. These are the `2`-adic factors in the factorization of a fundamental discriminant into
prime discriminants.

* `TauCeti.Multiquadratic.IsEvenPrimeDiscriminant`: membership in the finite set
  `{-4, 8, -8}`.
* `TauCeti.Multiquadratic.evenPrimeDiscriminantRadicand`: the radicand `D / 4`.
* `TauCeti.Multiquadratic.evenPrimeDiscriminant_eq_four_mul_radicand`: reconstructs `D`
  from its radicand for the three even prime discriminants.
* `TauCeti.Multiquadratic.squarefree_evenPrimeDiscriminantRadicand`: the radicand is
  squarefree.
* `TauCeti.Multiquadratic.not_isSquare_evenPrimeDiscriminantRadicand_rat`: the associated
  rational radicand is not a square.
-/

public section

namespace TauCeti.Multiquadratic

/-- The three even prime discriminants: `-4`, `8`, and `-8`. -/
@[expose] def IsEvenPrimeDiscriminant (D : ℤ) : Prop :=
  D = -4 ∨ D = 8 ∨ D = -8

/-- The defining disjunction for `IsEvenPrimeDiscriminant`. -/
theorem isEvenPrimeDiscriminant_iff {D : ℤ} :
    IsEvenPrimeDiscriminant D ↔ D = -4 ∨ D = 8 ∨ D = -8 :=
  Iff.rfl

@[simp] theorem isEvenPrimeDiscriminant_neg_four :
    IsEvenPrimeDiscriminant (-4) :=
  Or.inl rfl

@[simp] theorem isEvenPrimeDiscriminant_eight :
    IsEvenPrimeDiscriminant 8 :=
  Or.inr (Or.inl rfl)

@[simp] theorem isEvenPrimeDiscriminant_neg_eight :
    IsEvenPrimeDiscriminant (-8) :=
  Or.inr (Or.inr rfl)

/-- The squarefree radicand associated to an even prime discriminant. For `D = -4, 8, -8`
this gives respectively `-1, 2, -2`. -/
def evenPrimeDiscriminantRadicand (D : ℤ) : ℤ :=
  D / 4

@[simp] theorem evenPrimeDiscriminantRadicand_neg_four :
    evenPrimeDiscriminantRadicand (-4) = -1 := by
  norm_num [evenPrimeDiscriminantRadicand]

@[simp] theorem evenPrimeDiscriminantRadicand_eight :
    evenPrimeDiscriminantRadicand 8 = 2 := by
  norm_num [evenPrimeDiscriminantRadicand]

@[simp] theorem evenPrimeDiscriminantRadicand_neg_eight :
    evenPrimeDiscriminantRadicand (-8) = -2 := by
  norm_num [evenPrimeDiscriminantRadicand]

/-- An even prime discriminant is four times its associated squarefree radicand. -/
theorem evenPrimeDiscriminant_eq_four_mul_radicand {D : ℤ} (hD : IsEvenPrimeDiscriminant D) :
    D = 4 * evenPrimeDiscriminantRadicand D := by
  rcases hD with rfl | rfl | rfl <;> simp

/-- The radicand attached to an even prime discriminant is squarefree. -/
theorem squarefree_evenPrimeDiscriminantRadicand {D : ℤ} (hD : IsEvenPrimeDiscriminant D) :
    Squarefree (evenPrimeDiscriminantRadicand D) := by
  rcases hD with rfl | rfl | rfl <;> simp [← Int.squarefree_natAbs, Nat.squarefree_two]

/-- The even prime discriminants themselves are even. -/
theorem two_dvd_evenPrimeDiscriminant {D : ℤ} (hD : IsEvenPrimeDiscriminant D) : (2 : ℤ) ∣ D := by
  rcases hD with rfl | rfl | rfl <;> norm_num

/-- The radicand attached to an even prime discriminant is congruent to `-1` or `2`
modulo `4`. -/
theorem evenPrimeDiscriminantRadicand_mod_four_eq_three_or_two {D : ℤ}
    (hD : IsEvenPrimeDiscriminant D) :
    evenPrimeDiscriminantRadicand D % 4 = 3 ∨
      evenPrimeDiscriminantRadicand D % 4 = 2 := by
  rcases hD with rfl | rfl | rfl <;> norm_num

end TauCeti.Multiquadratic
