/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Lemmas
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Order.Hom.Basic


/-!
A linear fractional transformation `t ↦ (a * t + b) / (c * t + d)` over a field `𝕜` is
determined by its coefficient matrix `!![a, b; c, d]`, and the determinant `a * d - b * c`
controls how it separates points. This file records the algebraic identity behind that: the
transformation carries the displacement `t - w` to the displacement of the images scaled by
`(a * d - b * c) / ((c * t + d) * (c * w + d))`, and in particular, if it fixes `w`, it scales
the displacement `t - w` by that factor.

This is the computation that linearizes a linear fractional transformation at a fixed point.
Over `ℂ` it is what turns a Möbius transformation of the upper half-plane into a rotation between
the disc coordinates centred at a point and at its image, in
`TauCeti/Analysis/Complex/UpperHalfPlane/DiscCoordinate.lean`.

* `TauCeti.one_add_div_one_sub_sub_mul_div_one_sub`: affine factors under the chart
  `u ↦ u / (1 - u)` over a division ring.
* `TauCeti.moebius_sub_moebius`: the difference formula for a linear fractional transformation.
* `TauCeti.moebius_sub_of_fixed`: the difference formula for a linear fractional
  transformation at a fixed point.
* `TauCeti.neg_mul_moebius_add_ne_zero`, `TauCeti.moebius_inv_moebius`: away from the pole
  `c * t + d = 0`, the adjugate transformation `y ↦ (d * y - b) / (-c * y + a)` has nonzero
  denominator at `y = (a * t + b) / (c * t + d)` and recovers `t` when `a * d - b * c ≠ 0`.
* `RingHom.eq_map_neg_div_of_map_mul_add_map_eq_zero`: at the pole `f c * x + f d = 0` of a
  nonsingular linear fractional transformation with coefficients mapped along `f : K →+* L`,
  `x = f (-d / c)`.
* `TauCeti.apply_mul_add_div_mul_add_eq_of_int_le`: a function on a characteristic-zero field
  that is nonincreasing under nonsingular integer linear fractional transformations away from
  their poles is invariant under all nonsingular rational linear fractional transformations,
  including at the pole.
* `TauCeti.crossRatio_comp_eq_of_sub_eq_div`: maps with factorized differences preserve
  cross-ratios.
* `TauCeti.div_sub_inv_sub_div_sq_eq_div_sub_sub_div`: the partial-fraction identity for a pole
  under the inversion `w ↦ p - w⁻¹`.
* `TauCeti.siegel_identity`: Siegel's three-term identity for linear factors `x - θᵢ y`,
  divided by `(θ₁ - θ₀) (x - θ₂ y)`.
* `TauCeti.ne_one_of_mul_sub_mul_eq`, `TauCeti.div_eq_sub_mul_div_one_sub_of_mul_sub_mul_eq`:
  the quotient `t = (x - θ₀ y) / (x - θ₂ y)`, a linear fractional function of `x / y`, is not
  `1` when `θ₀ ≠ θ₂` and `y ≠ 0`, and the inverse transformation recovers
  `x / y = (θ₀ - t θ₂) / (1 - t)`. These are used in the reduction of Thue equations to unit
  equations, in `TauCeti/NumberTheory/UnitEquation/Thue/Basic.lean`.
* `TauCeti.one_sub_inv_one_sub_div`,
  `TauCeti.one_sub_div_eq_inv_one_sub_inv_one_sub_div`,
  `TauCeti.inv_eq_neg_inv_mul_inv_one_sub_div_mul`,
  `TauCeti.one_sub_div_mul_one_sub_mul_inv_one_sub_div`: inverse-substitution and factorization
  identities for the linear fractional variable `u = (1 - z / z₀)⁻¹`.
-/

public section

namespace RingHom

/-- At the pole `f c * x + f d = 0` of a linear fractional transformation with coefficients mapped
along a field homomorphism `f : K →+* L` and nonzero determinant `a * d - b * c`,
`x = f (-d / c)`. -/
theorem eq_map_neg_div_of_map_mul_add_map_eq_zero {K L : Type*} [Field K] [Field L]
    (f : K →+* L) {a b c d : K} {x : L} (hdet : a * d - b * c ≠ 0)
    (hx : f c * x + f d = 0) :
    x = f (-d / c) := by
  have hc : c ≠ 0 := by
    rintro rfl
    have hd : d = 0 := (map_eq_zero f).mp (by simpa using hx)
    exact hdet (by simp [hd])
  rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero f).mpr hc)]
  linear_combination hx

end RingHom

namespace TauCeti

/-- Away from the pole `c * t + d = 0`, a linear fractional transformation of nonzero determinant
`a * d - b * c` takes a value outside the pole `-c * y + a = 0` of its adjugate inverse. -/
theorem neg_mul_moebius_add_ne_zero {𝕜 : Type*} [Field 𝕜] {a b c d t : 𝕜}
    (hdet : a * d - b * c ≠ 0) (hjt : c * t + d ≠ 0) :
    -c * ((a * t + b) / (c * t + d)) + a ≠ 0 := by
  have hy : (a * t + b) / (c * t + d) * (c * t + d) = a * t + b := div_mul_cancel₀ _ hjt
  exact fun h0 ↦ hdet (by linear_combination (c * t + d) * h0 + c * hy)

/-- **Left-inverse identity for a linear fractional transformation.** Away from the pole
`c * t + d = 0`, the adjugate transformation `y ↦ (d * y - b) / (-c * y + a)` recovers `t` from
`y = (a * t + b) / (c * t + d)` whenever `a * d - b * c ≠ 0`. -/
theorem moebius_inv_moebius {𝕜 : Type*} [Field 𝕜] {a b c d t : 𝕜}
    (hdet : a * d - b * c ≠ 0) (hjt : c * t + d ≠ 0) :
    (d * ((a * t + b) / (c * t + d)) - b) / (-c * ((a * t + b) / (c * t + d)) + a) = t := by
  rw [div_eq_iff (neg_mul_moebius_add_ne_zero hdet hjt)]
  linear_combination (div_mul_cancel₀ (a * t + b) hjt)

end TauCeti
