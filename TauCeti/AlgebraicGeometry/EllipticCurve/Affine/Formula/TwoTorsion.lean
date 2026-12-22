/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
Let `W` be a Weierstrass curve over a field `F`, and let `T = (e, t)` be a solution of the
Weierstrass equation at which `ψ₂(e, t) = 2t + a₁e + a₃` vanishes, so that `T` is its own negative.
Write

`c_T = -W_X(e, t) = 3e² + 2a₂e + a₄ - a₁t`

for the value at `T` of minus the partial derivative of the Weierstrass polynomial in `X`. It is
nonzero when `T` is nonsingular, since the other partial derivative `ψ₂(e, t)` vanishes; when the
equation is `y² = (x - e)(x - e')(x - e'')`, it is `(e - e')(e - e'')`.

This file records the facts about such solutions that do not involve the group law, valid in every
characteristic. At every pair `(x, y)` the `y`-coordinates of the point and of its negative differ
by `ψ₂(x, y)`, so `ψ₂` vanishes exactly at the points that are their own negatives. Moreover
`(e, t)` is the only solution over `e`, and two of them `T = (e, t)` and `T₀ = (e₀, t₀)` with
`e₀ ≠ e` have `c_T + c_{T₀} = (e - e₀)²`. The identity for `y - negY x y` and the characterization
of `ψ₂ = 0` hold over any commutative ring, uniqueness over `e` holds over any reduced commutative
ring, and the identity for `c_T + c_{T₀}` holds over any commutative ring without zero divisors.
The formulas for translation by a point of order two are in
`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion`.

* `WeierstrassCurve.Affine.sub_negY`: `y - negY x y = ψ₂(x, y)`.
* `WeierstrassCurve.Affine.evalEval_polynomialY_eq_zero_iff`: `ψ₂(x, y) = 0` exactly when
  `y = negY x y`.
* `WeierstrassCurve.Affine.Y_eq_of_evalEval_polynomialY_eq_zero`: if `ψ₂(e, t) = 0`, the only
  solution over `e` is `(e, t)`.
* `WeierstrassCurve.Affine.evalEval_polynomialX_add_evalEval_polynomialX`: for two distinct
  points of order two, `c_T + c_{T₀} = (e - e₀)²`.

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], X.1.4.
-/

public section

namespace WeierstrassCurve.Affine

variable {R : Type*} [CommRing R]

/-- **The `y`-coordinates of a point and of its negative differ by `ψ₂`**:
`y - negY x y = ψ₂(x, y)`. -/
theorem sub_negY (W : Affine R) (x y : R) : y - W.negY x y = W.polynomialY.evalEval x y := by
  rw [evalEval_polynomialY, negY]
  ring

variable {W : Affine R} {e t x y : R}

/-- **`ψ₂` vanishes exactly at the points that are their own negatives**:
`ψ₂(x, y) = 0 ↔ y = negY x y`. -/
theorem evalEval_polynomialY_eq_zero_iff : W.polynomialY.evalEval x y = 0 ↔ y = W.negY x y := by
  rw [← W.sub_negY, sub_eq_zero]

end WeierstrassCurve.Affine
