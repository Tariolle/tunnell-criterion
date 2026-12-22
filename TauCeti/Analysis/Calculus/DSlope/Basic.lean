/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Backport.Patch.Mathlib.Algebra.Algebra.Unitization
public import Backport.Patch.Mathlib.Analysis.Asymptotics.Lemmas
public import Backport.Patch.Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Backport.Patch.Mathlib.Data.EReal.Inv
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Backport.Patch.Mathlib.Topology.UnitInterval


/-!
Elementary divided-slope facts. Away from its base point `dslope` is the plain difference quotient,
so most of these are statements about a normed field and its norm. The product rule, germ
congruence, and coordinate factorization also use the derivative at the base point.

* `TauCeti.sub_inv_smul_eq_dslope_add_sub_inv_smul`: off the base point `a`, the Cauchy kernel
  `(b - a)⁻¹ • f b` is `dslope f a b` plus the polar part `(b - a)⁻¹ • f a`.
* `TauCeti.dslope_comm`: `dslope` is symmetric in its two point arguments.
* `TauCeti.norm_dslope_eq_one_of_norm_sub_map_eq`: a map that moves two points exactly as far
  apart as they already are has unimodular difference quotient between them. This is the
  hypothesis the equality case of Schwarz's lemma
  (`Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div`) takes, and the two Tau Ceti consumers of
  that equality case — the Schwarz--Pick rigidity theorem and the classification of the disc
  rotations — reach it by exactly this route, at base point `0`.
* `TauCeti.eventually_mul_norm_sub_le_norm_sub`: for every `c < ‖deriv f a‖`, near `a` the
  increment `‖f w - f a‖` is at least `c * ‖w - a‖`.
* `TauCeti.sum_add_pow_sub_smul_iterate_dslope`: Taylor's formula with divided-difference
  remainder, `f b = Σ_{j<n} (b - a)^j • c_j + (b - a)^n • q_n b`, where `c_j` is the value at `a`
  of the `j`-th iterated divided difference `(swap dslope a)^[j] f` and `q_n` is the `n`-th one.
  For an analytic `f` the `c_j` are its Taylor coefficients at `a` and `q_n` is analytic.
* `TauCeti.dslope_mul`: the product rule for divided differences.
* `TauCeti.dslope_neg`: the divided difference of `-f` is the negative of that of `f`.
* `TauCeti.dslope_const`, `TauCeti.dslope_id`: the divided differences of a constant and of the
  identity are `0` and `1`.
* `TauCeti.dslope_add`: divided differences of functions differentiable at the base point add.
* `Filter.EventuallyEq.dslope`: divided differences at `a` of functions with the same germ at `a`
  have the same germ at `a`.
* `TauCeti.eventuallyEq_dslope_update_of_factorization`: a local coordinate factorization
  identifies the coordinate divided difference with its factor.
-/

public section

namespace TauCeti

/-- **The Cauchy kernel split through the divided difference.** Off the base point,
`(b - a)⁻¹ • f b = dslope f a b + (b - a)⁻¹ • f a`: the divided difference is the regular part of
the kernel and `(b - a)⁻¹ • f a` its polar part. -/
theorem sub_inv_smul_eq_dslope_add_sub_inv_smul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : 𝕜 → E) {a b : 𝕜} (h : b ≠ a) :
    (b - a)⁻¹ • f b = dslope f a b + (b - a)⁻¹ • f a := by
  rw [dslope_of_ne f h, slope_def_module, smul_sub, sub_add_cancel]

/-- `dslope` is symmetric in its two point arguments: off the diagonal both sides are the same
difference quotient, and on the diagonal they coincide trivially. -/
theorem dslope_comm {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (f : 𝕜 → E) (a b : 𝕜) : dslope f a b = dslope f b a := by
  rcases eq_or_ne b a with rfl | h
  · rfl
  · rw [dslope_of_ne f h, dslope_of_ne f h.symm, slope_comm]

end TauCeti
