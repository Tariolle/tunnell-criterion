/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import TauCeti.NumberTheory.NumberField.Quadratic.Norm
public import TauCeti.NumberTheory.NumberField.Index.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import TauCeti.NumberTheory.NumberField.Index.Exponent
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.RingTheory.RootsOfUnity.Basic
import Mathlib.NumberTheory.SumTwoSquares
import TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast
public import Backport.Patch.Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.Normed.Field.WithAbs
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.NumberTheory.DirichletCharacter.Basic
public import Backport.Patch.Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Backport.Patch.Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Backport.Patch.Mathlib.RingTheory.DedekindDomain.Different
public import Backport.Patch.Mathlib.RingTheory.DedekindDomain.Factorization
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
Let `K = ℚ(i)` be given as a number field with `IsCyclotomicExtension {4} ℚ K`, so that
`𝓞 K = ℤ[i]` for a primitive fourth root of unity `i`. This file records the elementary facts
about `ℤ[i]` that the primary normalisation of quartic reciprocity is computed with. The
coordinates of `ℤ[i]` in the basis `1, i` are described for every quadratic cyclotomic field in
`TauCeti.NumberTheory.NumberField.Cyclotomic.Quadratic`.

* `TauCeti.one_add_pow_four_of_sq_eq_neg_one`: for a square root `x` of `-1` in a commutative
  ring, `(1 + x)⁴ = -4`;
* `TauCeti.associated_one_add_of_sq_eq_neg_one`: in a domain, `1 + x` does not depend on the
  choice of the square root `x` of `-1` up to a unit;
* `TauCeti.one_add_pow_three_dvd_iff_four_dvd_mul`: in a domain with `2 ≠ 0`, divisibility by
  `(1 + x)³` is divisibility of the product with `1 + x` by `4`;
* `IsPrimitiveRoot.minpoly_toInteger_eq_X_sq_add_one`: the minimal polynomial of `i` is
  `X² + 1` in any field of characteristic zero, the hypothesis of the `GaussianRationals` API, which
  `GaussianRationals.minpoly_eq_X_sq_sub_C` converts to the `X² - C d` form of the
  quadratic-field API;
* `IsPrimitiveRoot.apply_intCast_add_intCast_mul_toInteger_of_four`: any ring-homomorphism-like
  map `σ` of `ℤ[i]` cubing the fourth roots of unity sends `a + b i` to `a - b i`;
* `IsPrimitiveRoot.norm_intCast_add_intCast_mul_toInteger_of_four`: the norm of `a + b i` is
  `a² + b²`;
* `IsPrimitiveRoot.odd_norm_intCast_add_intCast_mul_toInteger_iff_of_four`: the norm of `a + b i`
  is odd exactly when `a + b` is;
* `IsPrimitiveRoot.isUnit_intCast_add_intCast_mul_toInteger_iff_of_four`: `a + b i` is a unit
  exactly when `a² + b² = 1`;
* `TauCeti.finrank_eq_two_of_isCyclotomicExtension_four`: `[K : ℚ] = 2`;
* `TauCeti.isPrincipalIdealRing_ringOfIntegers_four`: `ℤ[i]` is a principal ideal domain;
* `TauCeti.exists_gal_apply_eq_pow_three_of_four`: complex conjugation of `ℤ[i]` cubes every
  fourth root of unity;
* `TauCeti.intCast_norm_eq_mul_of_four`: the norm of `x` is `x σ(x)` for such a conjugation `σ`,
  and `TauCeti.apply_apply_eq_self_of_four` records that `σ` is an involution;
* `TauCeti.exists_natCast_eq_mul_of_mod_four_ne_three`: a split or ramified rational prime is a
  product of conjugate Gaussian integers of absolute norm equal to that prime;
* `IsPrimitiveRoot.isCoprime_mul_sub_mul_mul_add_mul_of_four`: if `a + b i` and `c + d i` are
  coprime in `ℤ[i]` with coprime coordinate pairs `(a, b)` and `(c, d)`, then `a d - b c` and
  `a c + b d` are coprime in `ℤ`;
* `TauCeti.absNorm_span_natCast_four`: the absolute norm of `q ℤ[i]` is `q²`;
* `NumberField.RingOfIntegers.natCast_absNorm_span_singleton_of_four`: the absolute norm of
  `x ℤ[i]` is the norm of `x`;
* `TauCeti.prime_natCast_of_mod_four_eq_three`: a rational prime `q ≡ 3 (mod 4)` stays prime in
  `ℤ[i]`, and
  `TauCeti.idealQuotientMk_span_natCast_pow_eq_idealQuotientMk_apply_of_mod_four_eq_three`
  identifies the `q`-th power map on `ℤ[i] ⧸ q ℤ[i]` with complex conjugation.

The conjugation argument follows the cubic case in
[TauCetiProject/TauCeti#21047](https://github.com/TauCetiProject/TauCeti/pull/21047).
-/

public section

open NumberField Polynomial TauCeti.NumberField

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- A square root `x` of `-1` satisfies `(1 + x)⁴ = -4`. -/
theorem one_add_pow_four_of_sq_eq_neg_one {x : R} (hx : x ^ 2 = -1) : (1 + x) ^ 4 = -4 := by
  linear_combination (x ^ 2 + 4 * x + 5) * hx

end TauCeti

namespace IsPrimitiveRoot

variable {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 4)
include hζ

variable [NumberField K] [IsCyclotomicExtension {4} ℚ K]

end IsPrimitiveRoot

namespace TauCeti

variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

end TauCeti

namespace TauCeti

open IsCyclotomicExtension.Rat

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

end TauCeti

namespace IsPrimitiveRoot

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]
  {ζ : K} (hζ : IsPrimitiveRoot ζ 4)

end IsPrimitiveRoot

namespace TauCeti

open Ideal

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

end TauCeti

namespace NumberField.RingOfIntegers

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

end NumberField.RingOfIntegers

namespace TauCeti

open Ideal

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

end TauCeti
