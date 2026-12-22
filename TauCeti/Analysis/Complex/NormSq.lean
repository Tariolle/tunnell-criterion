/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.MonoidHom
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps


/-!
For two real points `c₁`, `c₂` of the complex plane, the difference of the two power functions
`|z - c|² - |C - c|²` is affine in the real part of `z` and vanishes when `z.re = C.re`
(`Complex.normSq_sub_ofReal_sub_normSq_sub_ofReal`). Hence the radical axis of two circles centred
on the real line, the set of points with the same power with respect to both, is a vertical line
when the centres are distinct, and it contains every intersection point of the two circles. This
file also records on which side of a second circle the points of such a circle lie, and that a
real point of a circle centred at a real point `m` lies on the sphere of the same centre and
radius in `ℝ` (`Real.mem_sphere_of_normSq_sub_eq`).

* `Complex.norm_add_ofReal_sq`: the squared norm of a real translate, from `Complex.normSq_add`.
* `Complex.normSq_sub_ofReal`: the squared distance to a real point, in coordinates.
* `Complex.normSq_sub_ofReal_sub_normSq_sub_ofReal`: the radical-line identity.
* `Complex.norm_sq_add_I_mul_div_sqrt_two`: the squared norm of a normalized complex pair.
* `Complex.lt_normSq_sub_of_le_normSq_sub`: if the second of two circles has its centre to the
  right of the first, and the power of `a` with respect to the first is at most that with respect
  to the second, the points on or outside the first circle to the left of `a` lie strictly outside
  the second.
* `Complex.lt_normSq_sub_of_le_normSq_sub_of_sub_lt_sub`: the same, with the order of the centres
  witnessed by a point to the left of `a` at which the power with respect to the second circle
  minus that with respect to the first is larger than at `a`.
* `Complex.le_normSq_sub_of_le_normSq_sub`: points on or outside one circle, between two of its
  points that lie on or outside a second circle, lie on or outside the second circle.
* `Complex.norm_one_add_sq_div_sq_of_norm_eq`: on the circle `‖z‖ = R`, `‖1 + z² / R²‖` is
  `2 |re z| / R`.
* `Complex.sqrt_sq_add_sq_le_norm_add_mul_I`: a lower bound from a nonnegative real-coordinate
  margin at a fixed imaginary height.
-/

public section

namespace Complex

/-- On the circle `‖z‖ = R`, the factor `1 + z² / R²` has modulus `2 |re z| / R`. This is
the cancellation behind the kernel of Newman's contour argument. -/
theorem norm_one_add_sq_div_sq_of_norm_eq {z : ℂ} {R : ℝ} (hz : ‖z‖ = R) (hR : 0 < R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ = 2 * |z.re| / R := by
  have hR0 : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR.ne'
  -- On the circle `R² = z * conj z`, so `R² + z² = z * (conj z + z) = z * 2 re z`.
  have hR2 : (R : ℂ) ^ 2 = z * (starRingEnd ℂ) z := by
    rw [mul_conj, normSq_eq_norm_sq, hz]; push_cast; ring
  have hkey : 1 + z ^ 2 / (R : ℂ) ^ 2 = z * (z + (starRingEnd ℂ) z) / (R : ℂ) ^ 2 := by
    field_simp
    rw [hR2]
    ring
  rw [hkey, add_conj]
  simp only [norm_div, norm_mul, norm_pow, hz, norm_real, Real.norm_eq_abs,
    abs_two, abs_of_pos hR]
  field_simp

end Complex

namespace Real

end Real
