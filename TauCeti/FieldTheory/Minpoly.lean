/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
This file collects reusable facts about minimal polynomials of elements with a power in the base
field, of quadratic elements, and of non-zero-divisors, and the fact that a minimal polynomial over
a field has a non-root in the field.

* `TauCeti.Algebra.minpoly_eq_X_pow_sub_C_of_pow_eq_of_natDegree_eq`: the minimal polynomial
  of an element `x` of an `F`-algebra with `x ^ n = r ∈ F` and minimal polynomial of degree `n`
  is `X ^ n - r`.
* `TauCeti.Algebra.exists_quadratic_relation_of_natDegree_minpoly_eq_two`: an element whose
  minimal polynomial has degree two satisfies a monic quadratic relation over the commutative
  base ring.
* `minpoly.coeff_zero_ne_zero_of_mem_nonZeroDivisors`: the minimal polynomial of an integral
  non-zero-divisor, in particular of an integral unit, has nonzero constant coefficient.
* `minpoly.exists_eval_ne_zero`: the minimal polynomial of an integral element of a domain over a
  field does not vanish at every point of the field.
-/

public section

open Polynomial nonZeroDivisors

namespace TauCeti.Algebra

/-- If `x ^ n = r` for some `r` in the base field and the minimal polynomial of `x` has degree
`n ≠ 0`, then this minimal polynomial is `X ^ n - r`.

Only the base `F` need be a field; `L` is an arbitrary `F`-algebra ring, so this also covers
elements of noncommutative algebras, such as `i` in a quaternion algebra. -/
theorem minpoly_eq_X_pow_sub_C_of_pow_eq_of_natDegree_eq {F L : Type*} [Field F] [Ring L]
    [Algebra F L] {x : L} {n : ℕ} {r : F} (hn : n ≠ 0)
    (hxn : x ^ n = algebraMap F L r) (hdegree : (minpoly F x).natDegree = n) :
    minpoly F x = X ^ n - C r := by
  have hxint : IsIntegral F x :=
    minpoly.ne_zero_iff.mp fun hzero ↦ hn <| by simpa [hzero, eq_comm] using hdegree
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hxint) (monic_X_pow_sub_C r hn)
    (minpoly.dvd F x (by simp [hxn])) ?_).symm
  rw [hdegree, natDegree_X_pow_sub_C]

end TauCeti.Algebra
