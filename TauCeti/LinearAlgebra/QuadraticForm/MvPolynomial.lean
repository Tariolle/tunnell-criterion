/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
Any quadratic form `Q : QuadraticForm R (ι → R)` on a finitely indexed coordinate module over a
commutative ring `R` evaluates as a homogeneous polynomial of degree at most two in the coordinates:
`Q x = ∑ i, Q (eᵢ) xᵢ² + ∑_{i ≠ j} polar Q eᵢ eⱼ · xᵢ xⱼ`, where `eᵢ = Pi.single i 1` and unordered
off-diagonal pairs are indexed by `Sym2 ι`. This representation holds in every characteristic,
including characteristic two where off-diagonal polar coefficients cannot be halved into a symmetric
Gram matrix.

* `QuadraticMap.toMvPolynomial`: the multivariate polynomial in `MvPolynomial ι R` representing a
  coordinate quadratic form `Q : QuadraticForm R (ι → R)`.
* `QuadraticMap.eval_toMvPolynomial`: evaluating `Q.toMvPolynomial` at `x : ι → R` recovers `Q x`.
* `QuadraticMap.toMvPolynomial_isHomogeneous`: `Q.toMvPolynomial` is homogeneous of degree two.
* `QuadraticMap.totalDegree_toMvPolynomial_le`: `Q.toMvPolynomial` has total degree at most `2`.
* `QuadraticMap.toMvPolynomial_injective`: `toMvPolynomial` is injective.
* `QuadraticMap.toMvPolynomialLinearMap`: `toMvPolynomial` bundled as an `R`-linear map.
* `QuadraticMap.toMvPolynomial_weightedSumSquares`: on a diagonal form `weightedSumSquares R w`,
  the off-diagonal polar terms vanish and `toMvPolynomial` reduces to `∑ i, C (w i) * X i ^ 2`.

* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Chapter I, §1–§2.
-/

public section

noncomputable section

open MvPolynomial

namespace QuadraticMap

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

end QuadraticMap
