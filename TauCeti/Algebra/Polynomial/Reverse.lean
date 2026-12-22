/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite


/-!
Reflection at a fixed degree bound preserves the multiplicity of each invertible root,
replacing that root by its inverse. For a nonzero polynomial, the multiplicity of zero in
the reflection is exactly the difference between the degree bound and the actual degree.
These statements apply to formal reversals after coefficient specialization, even when
specialization lowers the degree or annihilates the entire polynomial.

For evaluation in a semiring, reflection at any bound on the degree and reversal exchange
invertible roots with their inverses, even when the coefficient semiring or the target is
noncommutative. Multiplying evaluation at the inverse by the corresponding power of the
original point recovers the original evaluation. The division-semiring forms use ordinary
inverses at nonzero points.

The fixed-bound statements are useful for descending root sections from reciprocal
coordinates: a degree drop contributes roots at zero in the reflected family, while
all invertible roots retain their original multiplicities. In a translated reciprocal
coordinate, these correspond to the original finite roots away from the translation center.

The multiplicity transport at invertible roots works over arbitrary commutative rings,
including rings with zero divisors. The zero-root statements work over arbitrary rings.
No splitting hypothesis is needed.

Evaluating the reversal of `p` at `0` gives the leading coefficient of `p`, which is nonzero
when `p` is, and at a nonzero point `w` of a field it gives `w ^ d p(w⁻¹)`, where `d` is the
degree of `p`: the reversal is `p` read in the reciprocal coordinate.

The file also records how reversal interacts with products of monic polynomials and with the
binomials `X ^ n - C a`, which together compute the reverse of a characteristic polynomial that
factors into such binomials, and that reflection at a sum of degree bounds is multiplicative on
finite products (`Polynomial.reflect_prod`) and, over a semiring without zero divisors, so is
reversal (`Polynomial.reverse_prod_of_domain`); these compute the reflection or reversal of a
determinant of polynomials term by term. The reverse of a scalar multiple of a product of linear
factors with nonzero roots is again such a product in the reciprocal roots
(`Polynomial.reverse_C_mul_prod_X_sub_C`), unit-scalar multiplication preserves the leading-
coefficient-normalised reversal (`Polynomial.C_inverse_leadingCoeff_mul_reverse_C_mul`),
evaluating a unit-rescaled reversal in an algebra scales the evaluation
(`Polynomial.aeval_C_mul_reverse`, `Polynomial.aeval_C_units_mul_reverse`), and evaluating the
reversal of a degree-zero polynomial in an algebra yields the image of its leading coefficient
(`Polynomial.aeval_reverse_eq_algebraMap_leadingCoeff`,
`Polynomial.isUnit_aeval_reverse_of_natDegree_eq_zero`). Reflection at a degree bound stays within
that bound, also after a coefficient map, and its coefficient at the bound is the constant
coefficient; when a coefficient map preserves `natDegree p` (in particular, when it does not kill
the leading coefficient, or when the leading coefficient is a unit and the target is nontrivial),
it commutes with reversal (`Polynomial.reverse_map_of_natDegree_eq`,
`Polynomial.reverse_map_of_leadingCoeff_ne_zero`); reversal also commutes with any coefficient map
when `p.leadingCoeff` is a unit (`Polynomial.reverse_map_of_isUnit_leadingCoeff`). The reverse of
`(X - C a) ^ n` is `(1 - C a * X) ^ n`, and over a nontrivial ring its factor `1 - X` (for `a = 1`)
is nonzero.

A monic polynomial over a ring without zero divisors is reciprocal up to sign, `p.reverse = ±p`,
exactly when `p.reverse = C (p.coeff 0) * p` (`Polynomial.Monic.reverse_eq_C_coeff_zero_mul_iff`);
this is the shape in which the minimal polynomial of an inverse presents itself. The constant
coefficient of such a `p` is then `1` or `-1` (`Polynomial.Monic.coeff_zero_eq_one_of_reverse_eq`
and `Polynomial.Monic.coeff_zero_eq_neg_one_of_reverse_eq_neg`).

Finally, reflecting the difference `p(X) - p(X - a)` at a bound on the degree of `p`, its first
coefficient past the degree drop is `natDegree p * a * leadingCoeff p`: the top terms cancel and
the subleading term is read off from the Taylor expansion of `p` at `-a`.

Over a semifield, translating by `τ` and reflecting at a degree bound `d` sends the root `a⁻¹ + τ`
of `p` to the root `a` of `(taylor τ p).reflect d` (`Polynomial.isRoot_reflect_taylor_iff`), and
composing the degree-`d` reflection with `X - C a₀` evaluates to `(z - a₀) ^ d * P.eval (z - a₀)⁻¹`
with degree at most `d` and degree-`d` coefficient `P.eval 0`
(`Polynomial.eval_reflect_comp_X_sub_C`, `Polynomial.natDegree_reflect_comp_X_sub_C_le`,
`Polynomial.coeff_reflect_comp_X_sub_C`).

Over a field, reversal and reflection at a bound on the degree preserve splitting
(`Polynomial.Splits.reverse`, `Polynomial.Splits.reflect`).
-/

public section

namespace Polynomial

variable {R S : Type*}

/-- Reflection of a finite product, at the sum of degree bounds for its factors, is the product
of the reflections of the factors at their bounds. -/
theorem reflect_prod [CommSemiring R] {ι : Type*} (s : Finset ι) (f : ι → R[X]) (N : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ N i) :
    (∏ i ∈ s, f i).reflect (∑ i ∈ s, N i) = ∏ i ∈ s, (f i).reflect (N i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Finset.sum_empty, ← C_1, reflect_C,
      pow_zero, mul_one]
  | insert a s ha ih =>
    have hs : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, N i :=
      (natDegree_prod_le _ _).trans <|
        Finset.sum_le_sum fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      reflect_mul _ _ (h a (Finset.mem_insert_self a s)) hs,
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

end Polynomial
