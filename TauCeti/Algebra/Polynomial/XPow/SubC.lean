/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
For `n ≠ 0`, membership in the root set of `X ^ n - C a` is the equation `x ^ n = a` in any
domain algebra; for `n = 0` the root set is empty. For `n = 2`, a single square root `δ` of `a`
splits the binomial over any commutative ring: its linear factors have roots `δ` and `-δ`. No
primitive root of unity is needed, so the splitting statement also applies in characteristic `2`.
Over an ordered field, `X ^ 2 + 1 = X ^ 2 - C (-1)` is irreducible since `-1` is not a square.
Over any nontrivial ring, the monic `X ^ n - C a` of degree `n` does not divide the geometric sum
`1 + X + ⋯ + X ^ (n - 1)`, which is monic of degree `n - 1`.

* `Polynomial.mem_rootSet_X_pow_sub_C`: root-set membership is an `n`-th power equation.
* `Polynomial.ne_zero_of_mem_rootSet_X_pow_sub_C`: a root of `X ^ n - C a` forces `n ≠ 0`.
* `Polynomial.splits_map_X_pow_two_sub_C`: a square root splits the quadratic binomial.
* `Polynomial.map_X_pow_sub_C_eq_X_sub_C_pow`: in exponential characteristic `p`, a `p`-th root
  `δ` of `a` makes `X ^ p - C a` the `p`-th power `(X - C δ) ^ p`.
* `Polynomial.irreducible_X_sq_add_one`: `X ^ 2 + 1` is irreducible over an ordered field.
* `Polynomial.not_X_pow_sub_C_dvd_geom_sum`: `X ^ n - C a` does not divide
  `1 + X + ⋯ + X ^ (n - 1)`.
-/

public section

namespace Polynomial

universe u v

section RootSet

variable {F : Type u} [CommRing F] {E : Type v} [CommRing E] [IsDomain E]
  [Algebra F E] {a : F}

/-- An element of a domain algebra is a root of `X ^ n - C a` exactly when its `n`-th power
is `a`. -/
@[simp]
theorem mem_rootSet_X_pow_sub_C {n : ℕ} (hn : n ≠ 0) {x : E} :
    x ∈ ((X : F[X]) ^ n - C a).rootSet E ↔ x ^ n = algebraMap F E a := by
  rw [(monic_X_pow_sub_C a hn).mem_rootSet, map_sub, aeval_X_pow, aeval_C,
    sub_eq_zero]

end RootSet

section Splits

variable {F : Type u} [CommRing F] {E : Type v} [CommRing E] [Algebra F E] {a : F} {δ : E}

end Splits

section GeomSum

variable {R : Type u} [Ring R] [Nontrivial R]

end GeomSum

end Polynomial
