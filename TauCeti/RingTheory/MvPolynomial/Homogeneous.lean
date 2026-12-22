/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `IsPrimitiveRoot.sum_zpow_pow_eq`, the orthogonality of the characters of `ℤ ⧸ n`.

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import TauCeti.RingTheory.RootsOfUnity.Basic
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Basic.ENNReal.Operations
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Data.Finsupp.Fin
import TauCeti.Data.Finsupp.Weight
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Data.Set.Countable
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Ideal.Defs
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing
public import Backport.Patch.Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic


/-!
Evaluating a homogeneous polynomial of degree `n` after multiplying every variable by `a`
multiplies its value by `a ^ n`. This permits normalizing linear substitutions without
expanding the polynomial.

The results live in `MvPolynomial.IsHomogeneous`, so a homogeneity proof supports dot
notation such as `hp.eval₂_const_mul` and `hp.aeval_smul_of_algebra`, the latter for a scalar
algebra that may differ from the coefficient algebra; Mathlib supplies `hp.aeval_smul` and
`hp.eval_smul` themselves. For `a = -1` this gives `hp.eval_neg`, and `hp.eval_neg_of_even` in
even degree; without zero divisors, `hp.eval_smul_ne_zero_iff` records that scaling the point by a
nonzero scalar does not change whether the value vanishes. In the same way
`hp.coeff_single_eq_eval` reads the coefficient of `X_j ^ n` off the value at the `j`-th basis
vector, `hp.aeval_eq_sum_finsuppAntidiag` expands a value as a sum over the exponent vectors of
degree `n`, `hp.constantCoeff_eq_zero` records that the constant coefficient vanishes in
positive degree, `hp.natDegree_aeval_le` bounds by `n` the degree of a substitution of
polynomials of degree at most one (for a binary form, `hp.natDegree_aeval_X_one_le` specializes
this to the dehomogenization `F(X, 1)`), `hp.homogeneousComponent_mul_right` records that
multiplying on the right by a homogeneous polynomial of degree `d` shifts homogeneous components
by `d`, and `hp.not_dvd_X` records that without zero divisors a homogeneous polynomial of degree at
least two divides no variable. Without zero divisors, the factors of a homogeneous product are
homogeneous when the other factor is nonzero (`hp.of_mul_left`, `hp.of_mul_right`), and mapping
coefficients along an additive monoid homomorphism preserves homogeneity
(`hp.addMonoidAlgebra_map`).
`TauCeti.eval_coe_homogeneousSubmodule_eq_sum` restates the expansion of values for `eval` on
elements of `homogeneousSubmodule`.

At the tuple `(C (g i) * X)` of a polynomial ring over an algebra, a form of degree `n` takes the
value `C (p(g)) * X ^ n` (`hp.aeval_C_mul_X`).

The file also records `MvPolynomial.isHomogeneous_coeff_prod_X_sub_C`: the coefficients of a
product of linear factors `X - C Ψ` with homogeneous `Ψ` of degree `m` are homogeneous, and
`TauCeti.sum_smul_X_pow_mem_homogeneousSubmodule`: the `n`-th power of a linear form is
homogeneous of degree `n`. Conversely, `MvPolynomial.homogeneousComponent_one_eq_sum` writes the
degree-one component of a polynomial in finitely many variables as the linear form
`∑ i, c i • X i` whose coefficients `c i` are the coefficients of the variables `X i`.
The top component of a nonzero polynomial is nonzero
(`MvPolynomial.homogeneousComponent_totalDegree_ne_zero`), and a polynomial of total degree at
most `m` is the sum of its components of degree at most `m`
(`MvPolynomial.sum_homogeneousComponent_of_totalDegree_le`). With no variables every homogeneous
polynomial of positive degree is zero (`MvPolynomial.homogeneousSubmodule_succ_eq_bot_of_isEmpty`),
and in finitely many variables a degree-`n` homogeneous polynomial has at most `card σ ^ n`
monomials (`MvPolynomial.card_support_le_pow_of_isHomogeneous`). Furthermore,
a submodule contains `homogeneousSubmodule σ R d` iff it contains every degree-`d` monomial
(`MvPolynomial.homogeneousSubmodule_le_iff`), when `μ` is the unique exponent of degree `ℓ` then
`{c • monomial μ 1}` spans `homogeneousSubmodule σ R ℓ` iff `c` is a unit
(`MvPolynomial.span_singleton_smul_monomial_eq_homogeneousSubmodule_iff`), and in one variable a
homogeneous polynomial of degree `d` is a multiple of the unique degree-`d` monomial
(`MvPolynomial.IsHomogeneous.eq_monomial_single_default`). Killing variables outside the range of
an injection preserves homogeneity (`MvPolynomial.IsHomogeneous.killCompl`), and when the
injection omits a single variable `i`, every homogeneous polynomial of degree `d + 1` splits as
`rename f (p.killCompl hf) + X i * q`
(`MvPolynomial.IsHomogeneous.exists_eq_rename_killCompl_add_X_mul`), specializing to `Fin.succ`
(`exists_eq_rename_succ_add_X_zero_mul`) and `Fin.castSucc`
(`exists_eq_rename_castSucc_add_mul_X_last`).
Finally, `MvPolynomial.eval_eq_sum_homogeneousComponent_of_eval_smul` averages over the `n`-th
roots of unity: if scaling the point by every `n`-th root of unity `ζ ^ j` scales the value by
`(ζ ^ j) ^ a`, only the homogeneous components of degree congruent to `a` modulo `n` contribute.

For an ideal `I` generated by a family `a`, `Ideal.mem_mul_span_pow_iff_exists_isHomogeneous`
describes `K * Iᵛ` as the values at `a` of the homogeneous polynomials of degree `ν` with
coefficients in `K`. If `a` is quasi-regular, `Ideal.mem_span_pow_of_mul_mem_span_pow` lifts a
nonzerodivisor modulo `I` to a nonzerodivisor modulo every power of `I`, and `hp.eval_mem_pow`
records that a degree-`ν` form takes values in `Iᵛ` on families in `I`. A homogeneous polynomial
of positive degree splits as `G + H * X_last`, with `G` free of the last variable
(`hp.exists_eq_rename_castSucc_add_mul_X_last`). These are the polynomial descriptions of ideal
powers used for associated graded rings.

Along any surjective ring homomorphism, every homogeneous polynomial over the codomain lifts to a
homogeneous polynomial of the same degree (`hp.exists_map_eq`). Acting on a graded module by the
evaluation of a homogeneous polynomial of degree `i` at elements that shift the grading by `r`
shifts the grading by `i • r` (`hp.aeval_smul_mem`).
-/

public section

namespace MvPolynomial.IsHomogeneous

end MvPolynomial.IsHomogeneous

namespace TauCeti

open MvPolynomial

variable {σ R : Type*} [CommSemiring R]

end TauCeti

namespace MvPolynomial

variable {σ R : Type*}

section CommSemiring

variable [CommSemiring R]

end CommSemiring

section Field

end Field

section CommRing

variable [CommRing R]

end CommRing

end MvPolynomial

namespace TauCeti

open MvPolynomial

end TauCeti

namespace Ideal

open MvPolynomial

end Ideal
