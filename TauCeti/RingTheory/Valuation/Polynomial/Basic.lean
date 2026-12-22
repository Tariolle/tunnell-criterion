/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Polynomial.Gauss.Valuation.Basic
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.Operations
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic


/-!
A valuation takes value at most `1` on every polynomial expression in an element of value at most
`1`, provided the images of the coefficients also have value at most `1`.

Weighted coefficient bounds for products, powers, evaluation, and compositions of polynomials live
in `TauCeti/RingTheory/Valuation/Polynomial/Weighted.lean`. The constant-term estimate for
valuation subrings (`TauCeti.valuation_aeval_eq_one`) lives in
`TauCeti/RingTheory/Valuation/Polynomial/LocalSubring.lean`.

Over a valued field, a nonzero polynomial can be rescaled so that its coefficients have value at
most `1`, one coefficient is `1`, and all coefficients of higher degree have value below `1`. This
normalizes the polynomial relations used to bound the fibres of the valuation spectrum of a finite
algebra over a field.

* `Valuation.aeval_le_one`: `v (Polynomial.aeval t p) ≤ 1` whenever `v t ≤ 1` and the images of
  the coefficients have value at most `1`.
* `Valuation.exists_C_mul_coeff_eq_one`: a nonzero polynomial over a valued field has a scalar
  multiple with all coefficients of value at most `1`, a coefficient equal to `1`, and all
  coefficients of higher degree of value below `1`.

The place-at-infinity argument for isogenies in
`AlgebraicGeometry/EllipticCurve/Isogeny/InfinityPlace/Basic.lean` needs `Valuation.aeval_le_one`
to see that a pulled-back affine function of a Weierstrass curve — a polynomial in the pulled-back
coordinates — stays in the valuation ring at infinity.
-/

public section

namespace Valuation

variable {R L Γ₀ : Type*} [CommSemiring R] [Ring L] [Algebra R L]
  [LinearOrderedCommMonoidWithZero Γ₀]

/-- **A valuation integral on the coefficients is at most `1` on polynomial expressions in an
element of the integers.** -/
theorem aeval_le_one (v : Valuation L Γ₀) (hR : ∀ r : R, v (algebraMap R L r) ≤ 1)
    {t : L} (ht : v t ≤ 1) (p : Polynomial R) : v (Polynomial.aeval t p) ≤ 1 := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  exact (Polynomial.valuation_eval_le_gaussValuation v 1 _ ht).trans <|
    (Polynomial.gaussValuation_le_iff v 1).mpr fun i ↦ by
      rw [Polynomial.coeff_map, one_pow, mul_one]
      exact hR (p.coeff i)

end Valuation

namespace Valuation

open Polynomial

section Field

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

end Field

end Valuation

end
