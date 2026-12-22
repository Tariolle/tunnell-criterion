/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.RingDivision
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.PowerSeries.Order


/-!
Mathlib evaluates the resultant against the linear polynomial `X - C x` on either side
(`Polynomial.resultant_X_sub_C_left`, `Polynomial.resultant_X_sub_C_right`). This file records the
companion for the *reversed* polynomial `C x - X`, which is the shape that arises as `x - θ` in
`AdjoinRoot f`: the answer is `f.eval x`, with **no sign**.

The file also normalizes bounded resultants with a monic left argument. This makes the resultant
independent of the chosen valid right degree bound, as needed when comparing resultant-based
discriminant formulas that use different bounds, and makes `f.resultant` multiplicative in its
right argument with no leading-coefficient assumption on the right factors. Over an integrally
closed domain, vanishing of `f.resultant g` for a monic irreducible `f` is equivalent to `f ∣ g`.

That absence is the point. `C x - X` is `C (-1) * (X - C x)`, which contributes `(-1) ^ m`, and
`resultant_X_sub_C_right` contributes another `(-1) ^ m`, so the two cancel.

The resultant with `1 - t X` at a degree bound `n` for `f` is the value at `t` of the reversal
`reflect n f`, and the multiplicativity `Res(f₁ * f₂, g) = Res(f₁, g) * Res(f₂, g)` holds for
arbitrary valid degree bounds, the bounds adding. These are the identities behind Coleman's
spectral transform, whose rank is a specified degree bound rather than an actual degree.
Reversing both arguments at their degree bounds changes the resultant only by the sign
`(-1) ^ (m * n)`, with no degree hypothesis: the reversals permute the rows of the Sylvester
matrix and the columns within each of its two blocks.

Resultants taken at the actual degrees commute with any coefficient map preserving both
degrees, the form of base change used when comparing a resultant with its specializations.
Finally, the entries of the Sylvester matrix are written out explicitly, column by column, for
expanding its determinant term by term.

Since a resultant with a monic left argument is a unit exactly when the two polynomials are
coprime, coprimality can be read off a unit resultant; in particular, coprimality with a monic
polynomial lifts from the reductions modulo an ideal in the Jacobson radical.

* `Polynomial.sylvester_apply_of_lt`, `Polynomial.sylvester_apply_of_le`: the entries of the
  Sylvester matrix in its first `n` and its last `m` columns.
* `Polynomial.resultant_C_sub_X_right`
* `Polynomial.resultant_one_sub_C_mul_X_right`: `Res_(n,1)(f, 1 - t X) = (reflect n f)(t)`.
* `Polynomial.resultant_mul_left_of_natDegree_le`: multiplicativity in the left argument at
  arbitrary degree bounds.
* `Polynomial.resultant_prod_left_of_monic`: multiplicativity in a finite product of monic left
  arguments, at the actual degrees.
* `Polynomial.resultant_reflect`: reversing both arguments at their degree bounds multiplies the
  resultant by `(-1) ^ (m * n)`.
* `Polynomial.resultant_map_of_natDegree_eq`: resultants at the actual degrees commute with a
  coefficient map that preserves both degrees.
* `Polynomial.Monic.resultant_of_le`, `Polynomial.Monic.resultant_mul_right`,
  `Polynomial.Monic.resultant_prod_right`: for a monic left argument, the resultant is independent
  of the valid degree bound supplied for the right argument, and hence multiplicative in the right
  argument.
* `Polynomial.Monic.resultant_eq_zero_iff_dvd`: over an integrally closed domain, for a monic
  irreducible `f`, `f.resultant g = 0` iff `f ∣ g`.
* `Polynomial.resultant_sub_mem_of_map_eq`: polynomials congruent modulo an ideal have congruent
  resultants.
* `Polynomial.Monic.resultant_ne_zero_of_not_dvd`: over an integrally closed domain, a monic
  irreducible polynomial has nonzero resultant against every polynomial it does not divide.
* `Polynomial.resultant_congr_of_coeff_eq`: the resultant at degree bounds `m` and `n` only sees
  the coefficients of index at most `m` and `n`.
* `Polynomial.resultant_C_mul_X_add_C_C_mul_X_add_C`: `Res_{1,1}(a X + b, c X + e) = a e - b c`.
* `Polynomial.exists_mul_add_mul_eq_C_resultant_mul`: for `f`, `g` of degrees at most `m`, `n` and
  any `P` of degree less than `m + n` there are `p`, `q` of degrees less than `n`, `m` with
  `f p + g q = Res_{m,n}(f, g) P`.
* `Polynomial.isCoprime_of_isCoprime_map`: a monic polynomial and any polynomial whose reductions
  modulo an ideal in the Jacobson radical are coprime are themselves coprime.
* `Polynomial.IsDistinguishedAt.isUnit_resultant_of_isUnit_coeff_zero`: a polynomial distinguished
  at an ideal contained in the Jacobson radical has unit resultant with every polynomial whose
  constant coefficient is a unit.

`Polynomial.resultant_C_sub_X_right` is adapted from Michael Stoll's `EllipticCurves`
(`github.com/MichaelStollBayreuth/EllipticCurves`, Apache-2.0) at commit
`66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e`, `EllipticCurves/Mathlib/Basic.lean` line 615, where
it is a Mathlib-bound prerequisite of the explicit `2`-descent.
-/

public section

namespace Polynomial

section Sylvester

variable {S : Type*} [Semiring S]

end Sylvester

variable {R : Type*} [CommRing R]

end Polynomial

namespace TauCeti

open Polynomial

variable {R : Type*} [CommRing R]

/-- For monic `f`, `f.resultant g` does not depend on which valid upper bound is supplied for the
degree of `g`. -/
theorem _root_.Polynomial.Monic.resultant_of_le {f g : R[X]} (hf : f.Monic) {n : ℕ}
    (hn : g.natDegree ≤ n) : f.resultant g f.natDegree n = f.resultant g := by
  have hn' : n = g.natDegree + (n - g.natDegree) :=
    (Nat.add_sub_cancel' hn).symm
  conv_lhs => rw [hn']
  rw [Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl, Polynomial.coeff_natDegree,
    hf.leadingCoeff, one_pow, one_mul]

end TauCeti

namespace Polynomial

variable {R : Type*} [CommRing R]

end Polynomial
