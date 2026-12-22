/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Johannes Hölzl, Kim Morrison, Jens Wagemaker

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.Algebra.Polynomial.Basic
public import Backport.Patch.Mathlib.Algebra.Polynomial.Coeff
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic

/- Declarations of `Mathlib.Algebra.Polynomial.Degree.Operations` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Lemmas for calculating the degree of univariate polynomials

## Main results
- `degree_mul` : The degree of the product is the sum of degrees
- `leadingCoeff_add_of_degree_eq` and `leadingCoeff_add_of_degree_lt` :
    The leading coefficient of a sum is determined by the leading coefficients and degrees
-/

@[expose] public section

noncomputable section

open AddMonoidAlgebra Finsupp Finset

open Polynomial

namespace Polynomial

universe u v

variable {R : Type u} {S : Type v} {a b c : R} {n m : ℕ}

section Semiring

variable [Semiring R] [Semiring S] {p q : R[X]}

-- We need the explicit `Decidable` argument here because an exotic one shows up in a moment!

end Semiring

section Ring

variable [Ring R]

end Ring

section Semiring

variable [Semiring R] {p q : R[X]}

end Semiring

section NontrivialSemiring

variable [Semiring R] [Nontrivial R] {p : R[X]} (n : ℕ)

--  This lemma explicitly does not require the `Nontrivial R` assumption.

end NontrivialSemiring

section Ring

variable [Ring R] {p q : R[X]}

end Ring

section Nontrivial

variable [Nontrivial R]

section Semiring

variable [Semiring R]

end Semiring

end Nontrivial

section Semiring

variable [Semiring R]

variable [NoZeroDivisors R] {p q : R[X]}

end Semiring

section CommSemiring
variable [CommSemiring R] {p : R[X]} (hp : p.Monic)
include hp

end CommSemiring

section Ring

variable [Ring R]

variable [Nontrivial R]

theorem natDegree_X_pow_sub_X (hn : 1 < n) : (X ^ n - X : R[X]).natDegree = n := by
  rw [natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · simpa

theorem X_pow_sub_X_ne_zero (hn : 1 < n) : (X ^ n - X : R[X]) ≠ 0 :=
  ne_zero_of_natDegree_gt (hn.trans_eq (natDegree_X_pow_sub_X hn).symm)

end Ring
end Polynomial
