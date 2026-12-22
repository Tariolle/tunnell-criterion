/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Complex.Basic
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.MonoidHom
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Backport.Patch.Mathlib.Data.EReal.Inv
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.Topology.UnitInterval


/-!
The quotient `z₂ / z₁` of two points of an open half-plane through the origin is never a
nonpositive real, so it lies in `Complex.slitPlane`. The half-plane is encoded by a normal
direction `a`: its members are the `z` with `0 < (conj a * z).re`. Specializations to the
four axis-aligned half-planes cover the common cases. Points within distance `1` of `1` lie in
the right half-plane, so this applies to quotients of nearly equal points; correspondingly, the
closed ball around `1` of radius `r` lies in the slit plane iff `r < 1`. A relative
displacement smaller than the distance to a pole also gives a slit-plane quotient; in particular
`1 + a / z` lies in the slit plane when `‖a‖ < ‖z‖`. So does `b / a` when the triangle inequality
`‖a - b‖ ≤ ‖a‖ + ‖b‖` is strict, the symmetric form of Rouché's hypothesis. A product of two
points in the right half-plane lies in the slit plane as well, and positive real scaling preserves
it. A real line `t ↦ 1 + t c` with nonreal direction `c` stays in the slit plane.

For a point `z ≠ 1` of the unit circle, `-z` lies in the slit plane, and for a point `z ≠ 1` of
the closed unit disc, `1 - z` has positive real part. When `‖x‖ + ‖y‖ < 1`, the point
`x / (1 - y)` lies in the open unit disc, hence `1 - x / (1 - y)` lies in the slit plane.

Translating a point of the slit plane by a nonnegative real number keeps it in the slit plane,
and translating a point of `slitPlane ∪ {0}` by a positive one lands in the slit plane.
The module also records a locally uniform lower bound for the distance from a point of the slit
plane to the closed negative half-axis. This bound locally dominates slit-plane kernels and thus
supports differentiation and holomorphy arguments for parameter-dependent Stieltjes integrals.
For `x` in the slit plane, `‖t + x‖` grows at least linearly in the real number `t ≥ 0`; this
controls integrands of the form `(t + x) ^ s` over `t ∈ (0, ∞)`, such as those of Carlson's
symmetric elliptic integrals.
For `x ∈ slitPlane ∪ {0}`, the quotient `a / (t + x)` is continuous for `t > 0` and the term
`x / (t + x) · t` stays bounded.

These criteria feed logarithm evaluations of index integrals: a curve piece confined to a
half-plane about the winding point has slit-compatible chord ratios, so its index integral
is a principal logarithm. The plane slit along the complement of a convex real set `S` is open
when `S` is, and star-shaped about every point of `S`
(`TauCeti.isOpen_setOf_im_ne_zero_or_re_mem`, `Convex.starConvex_setOf_im_ne_zero_or_re_mem`);
it meets the real axis exactly in `S`. The principal cut plane `{z : ℂ | 1 - z ∈ slitPlane}`
contains the open unit disc and is open, star-convex about every real point `x < 1` (in
particular about `0`), and preconnected, and is preserved under scaling by `[0, 1]`. So, for
every `m`, the pullback `{z : ℂ | 1 - z ^ m ∈ slitPlane}` is open, star-convex about `0`, and
connected for `0 < m`.

The doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞)) = {z | 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane}` is
exactly where `1 - z²` lies in the slit plane, so it is open and connected; the Möbius map
`z ↦ (1 + z) / (1 - z)` sends it bijectively onto the slit plane. On the cut plane
`ℂ \ (-∞, 1] = {z | z - 1 ∈ slitPlane}`, which is open and star-convex about `2`, the points `z`,
`z + 1`, `(z + 1) / (z - 1)` and `1 - z⁻²` lie in the slit plane, and so does `z² - 1` in the right
half-plane.

* `Complex.closedBall_one_subset_slitPlane_iff`
* `Complex.conj_mem_slitPlane`, `Complex.mem_slitPlane_iff_add_ofReal_ne_zero`
* `Complex.neg_mem_slitPlane_of_norm_eq_one`, `Complex.re_one_sub_pos`
* `Complex.one_sub_mul_ofReal_mem_slitPlane`, `Complex.one_sub_ofReal_mul_mem_slitPlane`,
  `Complex.one_sub_sub_neg_mul_ofReal_mem_slitPlane`,
  `IsCompact.exists_le_norm_one_sub_ofReal_mul`
* `Complex.one_sub_mem_slitPlane_iff`, `Complex.one_sub_mem_slitPlane_of_norm_lt_one`
* `Complex.norm_div_one_sub_lt_one`
* `Complex.isOpen_setOf_one_sub_mem_slitPlane`,
  `Complex.starConvex_setOf_one_sub_mem_slitPlane`,
  `Complex.starConvex_ofReal_setOf_one_sub_mem_slitPlane`,
  `Complex.starConvex_zero_setOf_one_sub_mem_slitPlane`,
  `Complex.isPreconnected_setOf_one_sub_mem_slitPlane`
* `Complex.isOpen_setOf_one_sub_pow_mem_slitPlane`,
  `Complex.starConvex_zero_setOf_one_sub_pow_mem_slitPlane`,
  `Complex.isConnected_setOf_one_sub_pow_mem_slitPlane`
* `Complex.one_sub_sq_mem_slitPlane_iff`, `Complex.one_add_div_one_sub_mem_slitPlane_iff`,
  `Complex.bijOn_one_add_div_one_sub`,
  `Complex.isOpen_setOf_one_sub_mem_slitPlane_and_one_add_mem_slitPlane`,
  `Complex.isConnected_setOf_one_sub_mem_slitPlane_and_one_add_mem_slitPlane`
* `Complex.mem_slitPlane_of_sub_one_mem_slitPlane`,
  `Complex.add_one_mem_slitPlane_of_sub_one_mem_slitPlane`,
  `Complex.add_one_div_sub_one_mem_slitPlane`, `Complex.sq_sub_one_mem_slitPlane`,
  `Complex.one_sub_inv_sq_mem_slitPlane_iff`, `Complex.one_sub_inv_sq_mem_slitPlane`
* `Complex.isOpen_setOf_sub_one_mem_slitPlane`,
  `Complex.starConvex_ofReal_setOf_sub_one_mem_slitPlane`,
  `Complex.isConnected_setOf_sub_one_mem_slitPlane`
* `TauCeti.isOpen_setOf_im_ne_zero_or_re_mem`, `Convex.starConvex_setOf_im_ne_zero_or_re_mem`,
  `TauCeti.ofReal_mem_setOf_im_ne_zero_or_re_mem_iff`
* `TauCeti.div_sub_mem_slitPlane_of_dist_lt_dist`, `TauCeti.one_add_div_mem_slitPlane`
* `TauCeti.mem_slitPlane_of_norm_one_sub_lt_one_add`,
  `TauCeti.div_mem_slitPlane_of_norm_sub_lt_add`
* `TauCeti.div_mem_slitPlane_of_re_conj_mul_pos`
* `TauCeti.re_pos_of_norm_sub_one_lt_one`, `TauCeti.one_sub_div_re_pos`,
  `TauCeti.norm_sub_ofReal_le_max_of_mem_Icc`,
  `TauCeti.one_sub_inv_mem_slitPlane_iff`, `TauCeti.one_sub_inv_mem_slitPlane`
* `TauCeti.div_mem_slitPlane_of_re_pos`, `…_of_re_neg`, `…_of_im_pos`, `…_of_im_neg`
* `TauCeti.mul_mem_slitPlane_of_re_pos`
* `TauCeti.ofReal_mul_mem_slitPlane`, `TauCeti.div_ofReal_mem_slitPlane`
* `TauCeti.sub_mem_slitPlane_of_im_le_zero`
* `TauCeti.ofReal_add_mem_slitPlane`, `TauCeti.add_ofReal_mem_slitPlane`,
  `TauCeti.forall_natCast_add_mem_slitPlane_iff`,
  `TauCeti.ofReal_add_mem_slitPlane_of_mem_union`
* `TauCeti.ofReal_mem_slitPlane_union_zero`, `TauCeti.mem_slitPlane_union_zero_iff`
* `TauCeti.ne_neg_natCast_of_mem_slitPlane`, `TauCeti.natCast_add_ne_zero_of_mem_slitPlane`
* `TauCeti.exists_pos_forall_mem_ball_mul_one_add_le_norm_add`,
  `TauCeti.exists_pos_forall_mem_mul_one_add_le_norm_add_of_isCompact`
* `TauCeti.exists_pos_mul_one_add_le_norm_ofReal_add`
* `TauCeti.exists_norm_div_ofReal_add_mul_le`, `TauCeti.continuousOn_div_ofReal_add`
* `TauCeti.exists_norm_inv_ofReal_add_le` -- `(t + p)⁻¹ = O((1 + t)⁻¹)` for `p ∈ slitPlane`
-/

public section

open Complex
open scoped NNReal

namespace TauCeti

/-- If `‖a‖ < ‖z‖`, then `1 + a / z` lies in the slit plane. -/
theorem one_add_div_mem_slitPlane {a z : ℂ} (h : ‖a‖ < ‖z‖) : 1 + a / z ∈ slitPlane :=
  mem_slitPlane_of_norm_lt_one <| by
    rwa [norm_div, div_lt_one ((norm_nonneg a).trans_lt h)]

/-- If `y` is closer to `x` than `x` is to `w`, then the quotient `(y - w) / (x - w)` lies in the
slit plane. -/
theorem div_sub_mem_slitPlane_of_dist_lt_dist
    {x y w : ℂ} (h : dist y x < dist x w) :
    (y - w) / (x - w) ∈ slitPlane := by
  have hne : x - w ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (dist_nonneg.trans_lt h))
  have hsub : (y - w) / (x - w) = 1 + (y - x) / (x - w) := by field_simp; ring
  rw [hsub]
  exact one_add_div_mem_slitPlane (by simpa only [dist_eq_norm] using h)

end TauCeti

namespace Complex

/-! ### The doubly cut plane `ℂ \ ((-∞, -1] ∪ [1, ∞))` -/

/-! ### The cut plane `ℂ \ (-∞, 1]` -/

end Complex

end
