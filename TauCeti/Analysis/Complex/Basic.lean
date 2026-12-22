/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Semireal.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.IntermediateValue
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.MonoidHom
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Analysis.Complex.Exponential
public import Backport.Patch.Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps


/-!
Complex conjugation is an isometry fixing the real axis (Mathlib's `Complex.dist_conj_conj`), so
it maps every open or closed disc centred on the real axis to itself. Such discs are the natural
domains for reflection across the real axis, for instance the even reflection
`TauCeti.evenReflection`. A disc centred in the closed upper half-plane is not invariant, but
its mirror image meets the closed upper half-plane inside the disc itself, since a point of the
closed upper half-plane is at least as close to such a centre as to its mirror image
(`TauCeti.dist_le_dist_conj_of_im_nonneg`, `TauCeti.mem_ball_of_conj_mem_ball_of_im_nonneg`).
Any set becomes invariant under conjugation once its mirror image is added
(`TauCeti.conj_mem_union_preimage_conj`).
Conjugation maps the real axis into itself
(`TauCeti.mapsTo_conj_setOf_im_eq_zero`), whereas the rotation `z ↦ I z` does not
(`TauCeti.not_mapsTo_I_mul_setOf_im_eq_zero`). A function `f : ℂ → ℂ` that commutes with
conjugation is real on the real line (`TauCeti.ofReal_re_apply_of_forall_conj`).

Conjugation also preserves norms (Mathlib's `Complex.norm_conj`), so the norm of
`1 - conj w * z` is symmetric in `z` and `w` (`Complex.norm_one_sub_conj_mul_comm`). This
expression is the denominator of the Möbius automorphisms of the unit disc and of the
pseudo-hyperbolic expression. For `w` on the unit circle it has the norm of `z - w`
(`Complex.norm_one_sub_conj_mul`), and for `z` in the closed unit disc it lies in the closed right
half-plane (`Complex.re_one_sub_conj_mul_nonneg`; strictly inside it for `z` in the open disc,
`Complex.re_one_sub_conj_mul_pos`), by the bound `re (conj u * e) ≤ ‖u‖ ‖e‖`
(`Complex.re_conj_mul_le`).

For `a`, `b`, `c` in the closed unit disc, the quantities `1 - re (a * conj b)` are nonnegative
(`Complex.one_sub_re_mul_conj_nonneg`, which only needs `‖a‖ ‖b‖ ≤ 1`), they vanish exactly when
`a = b` has modulus `1` (`Complex.re_mul_conj_eq_one_iff`), and their square roots satisfy the
triangle inequality `√(1 - re (a * conj c)) ≤ √(1 - re (a * conj b)) + √(1 - re (b * conj c))`
(`Complex.sqrt_one_sub_re_mul_conj_le`, with the squared form
`Complex.one_sub_re_mul_conj_le`): indeed `2 (1 - re (a * conj b))` is
`‖a - b‖² + (1 - ‖a‖²) + (1 - ‖b‖²)`. At the points `z`, `1`, `conj w` this reads
`√(1 - re (z * w)) ≤ √(1 - re z) + √(1 - re w)` (`Complex.sqrt_one_sub_re_mul_le`). These are the
pointwise inequalities behind the triangle inequalities for the pretentious distance between
multiplicative functions.

As a continuous real-linear equivalence, conjugation is its own inverse (`Complex.conjCLE_symm`,
the counterpart of Mathlib's `Complex.conjLIE_symm`). Composing conjugation with negation gives
the real-linear isometry `Complex.negConjLIE`, the reflection `z ↦ -conj z` across the imaginary
axis.

If `c * a = conj c * b` for every complex `c`, then `a = b = 0`
(`Complex.eq_zero_of_forall_mul_eq_conj_mul`).

The real part of `exp (θ * I) ^ j` is `cos (j θ)` (`Complex.re_exp_ofReal_mul_I_pow`), the real
part of de Moivre's formula.

Inversion preserves both the open and closed right half-planes: `z⁻¹` has positive
(respectively nonnegative) real part exactly when `z` does (`Complex.inv_re_pos`,
`Complex.inv_re_nonneg`). Under a reflection symmetry `f (a - z) = c * conj (f (conj z))`, a
one-sided upper bound `Re ρ ≤ B` on all zeros of `f` confines every zero to the bounded vertical
strip `|Re ρ| ≤ max B |Re a - B|` (`TauCeti.abs_re_le_max_of_re_le_of_sub_conj`).

The map `y ↦ r² / y` (inversion in the circle of radius `r` followed by conjugation) satisfies
`‖conj x - r² / y‖ ≤ 3 ‖x - y‖` for `‖x‖ ≤ r ≤ ‖y‖` (`Complex.norm_conj_sub_sq_div_le`).

The scalar Cayley expression `1 + (z - conj z) / (r - z)` has unit norm for real `r`.
When `z ≠ r`, it is the quotient `(r - conj z) / (r - z)` of a complex number's conjugate
by itself; at `z = r`, Lean's totalized inverse gives value one.

Two integers whose images in `ℂ` are at distance less than `1` are equal, and on any compact
subset of `ℂ` avoiding the nonpositive integers `-ℕ`, the shifted norms `‖(n : ℂ) + c‖` have a
positive uniform lower bound (`IsCompact.exists_pos_le_norm_natCast_add`). Moreover, the natural
numbers embedded in `ℂ` form a closed set (`Complex.isClosed_range_natCast`), and negating
`x + y * I` reflects both real coordinates (`Complex.neg_ofReal_add_mul_I`).

The oriented area `Im (conj ω₁ ω₂)` of the parallelogram spanned by `ω₁`, `ω₂` satisfies
`2 i Im (conj ω₁ ω₂) = ω₂ conj ω₁ - ω₁ conj ω₂` (`TauCeti.two_mul_I_mul_im_conj_mul`).

A shift `s + μ` stays off the real axis when `|Im μ| < |Im s|`
(`Complex.add_im_ne_zero_of_abs_im_lt`).

The canonical embedding of an `RCLike` field into `ℂ` is bundled as
`TauCeti.toComplexStarAlgHom`, so real star-algebra constructions can be transported to `ℂ`.

Dividing by a natural number does not increase the norm, so `‖(a z + b) / M‖ ≤ ‖a‖ C + ‖b‖`
whenever `‖z‖ ≤ C` (`Complex.norm_mul_add_div_natCast_le`). If `s + β` vanishes for no natural
number `s ≥ 1`, then `‖s + β‖ ≥ c s` for some `c > 0` and all `s ≥ 1`
(`Complex.exists_pos_mul_le_norm_natCast_add`).

The imaginary parts of a point in a ball of radius `r` around `z` have absolute value greater
than `|z.im| - r` (`Complex.abs_im_sub_lt_abs_im_of_mem_ball`).

The real coordinates `equivRealProdCLM : ℂ ≃L[ℝ] ℝ × ℝ` do not increase distances, so they map the
disc of radius `r` about `equivRealProdCLM.symm z₀` into the square `B_r(z₀)` of `ℝ × ℝ`
(`Complex.dist_equivRealProdCLM_le`).

A point of the closed disc of centre `c` and radius `ρ` has real part in `[c.re - ρ, c.re + ρ]`
(`Complex.re_mem_Icc_of_norm_sub_le`, and `Complex.re_mem_Icc_of_normSq_sub_le` for the disc
written as `normSq (w - c) ≤ ρ ^ 2` with `0 ≤ ρ`). Two complex numbers whose real parts have the
same absolute value compare in norm as their imaginary parts compare in absolute value
(`Complex.norm_le_norm_iff_abs_im_le_abs_im_of_abs_re_eq`). Hence moving up the vertical ray from a
point `z` of the closed upper half-plane does not decrease the norm
(`Complex.norm_le_norm_add_ofReal_mul_I`), and every point `z + s * I` of the vertical line
through such a `z` has norm at least `(‖z‖ + s) / 2`
(`Complex.norm_add_div_two_le_norm_add_ofReal_mul_I`).

The difference of the real parts of two points is at most their distance
(`Complex.re_sub_re_le_dist`), their squared distance is the sum of the squares of the differences
of their real and imaginary parts (`Complex.sq_dist_eq_re_im`), and if the distance is at most the
difference of the real parts then the imaginary parts agree
(`Complex.im_eq_im_of_dist_le_re_sub_re`). A closed disc `closedBall c R` with `θ + R < c.re`,
and an open disc `ball c R` with `θ + R ≤ c.re`, lie in the open half-plane `{z | θ < z.re}`
(`Complex.closedBall_subset_setOfPred_lt_re`, `Complex.ball_subset_setOfPred_lt_re`).

On the closed right half-plane `0 ≤ z.re`, `1 + z` has real part and norm at least `1`
(`Complex.one_le_re_one_add`, `Complex.one_le_norm_one_add`).

For `t ∈ [0, 1]`, `‖t y‖ ≤ ‖y‖` (`Complex.norm_ofReal_mul_le`); hence for real `x` with
`‖y‖ < x` the segment `x + t y`, `t ∈ [0, 1]`, from `x` to `x + y` lies in the open right
half-plane and in the slit plane (`Complex.re_ofReal_add_mul_pos`,
`Complex.ofReal_add_mul_mem_slitPlane`).

At height `1 ≤ |Im s|`, a point `s` is at distance at least `1` from `1`
(`Complex.one_le_norm_sub_one`), so `s ≠ 1` (`Complex.ne_one_of_one_le_abs_im`) and
`‖(s - 1)⁻¹‖ ≤ 1` (`Complex.norm_inv_sub_one_le_one`). For real `1 ≤ r`,
`‖(r : ℂ) - 1‖ = r - 1` (`Complex.norm_ofReal_sub_one`). For real `0 ≤ c ≤ 2`, the point `c` lies
in the closed unit disc about `1` (`Complex.norm_one_sub_ofReal_le_one`), so every point is at most
`1` farther from `c` than from `1` (`Complex.norm_sub_ofReal_le_norm_sub_one_add_one`).

Any point `w` on the boundary of the square `[-ε, ε] × [-ε, ε]` satisfies `ε ≤ ‖w‖ ≤ 2 * ε`
(`Complex.norm_bounds_of_abs_re_le_of_abs_im_le`).

A real linear isometry from the plane maps `i` to a unit vector (`LinearIsometry.norm_map_I`).

A negation-invariant subset `S ⊆ ℂ` disjoint from the real axis decomposes as the disjoint union
of two copies of its upper-half-plane part `{ρ ∈ S | 0 < ρ.im}`
(`Complex.upperHalfSumEquivOfNegInvariant`).

There is no ring homomorphism from `ℂ` to a semireal semiring, such as `ℝ` or any linearly
ordered ring (`Complex.instIsEmptyRingHom`).

An `n`-th root (`n ≠ 0`) of a complex number `w` with `w * conj w = 1` has its inverse as
conjugate (`Complex.conj_eq_inv_of_pow_eq`).

Around any `w₀ : ℂ` whose real part avoids a closed real set `s` (in particular `-σ - ℕ`), an
open disc `Metric.ball w₀ δ` keeps `w.re ∉ s` and preserves which side of `w.re` each `y ∈ s`
lies on (`Complex.exists_ball_re_notMem_and_lt_iff`,
`Complex.exists_ball_re_add_ne_neg_natCast_and_lt_iff`).
-/

public section

open scoped ComplexConjugate

namespace TauCeti

open ComplexConjugate Metric

variable {x₀ z : ℂ} {r : ℝ}

variable {E : Type*} [TopologicalSpace E] {τ : E → E} {U : Set E} {ρ : ℝ}

end TauCeti

namespace Complex

open ComplexConjugate

/-- Dividing by a natural number does not increase the norm, so the point `(a z + b) / M` has
norm at most `‖a‖ C + ‖b‖` when `‖z‖ ≤ C`. For `M = 0` the quotient is `0` by Lean's convention
`x / 0 = 0`. -/
theorem norm_mul_add_div_natCast_le (M : ℕ) (a b : ℂ) {z : ℂ} {C : ℝ} (hz : ‖z‖ ≤ C) :
    ‖(a * z + b) / M‖ ≤ ‖a‖ * C + ‖b‖ := by
  rw [norm_div, Complex.norm_natCast]
  exact (div_nat_le_self_of_nonnneg (norm_nonneg _) M).trans
    (norm_add_le_of_le (norm_mul_le_of_le le_rfl hz) le_rfl)

end Complex
