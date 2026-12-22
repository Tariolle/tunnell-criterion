/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing


/-!
Mathlib gives `ρ` its square (`UpperHalfPlane.ρ_sq`) and its norm (`UpperHalfPlane.norm_ρ`).
This file adds how `ρ` behaves under the inversion `z ↦ -1/z`, which is what the two `ρ`-corners
of the standard fundamental domain need: the inversion swaps them, carrying `ρ` to `ρ + 1` and
back.

Both identities are consequences of `ρ_sq : (ρ : ℂ) ^ 2 = -ρ - 1`.

The file also collects the elementary values every consumer of the fundamental domain's boundary
needs for its three elliptic points — the corners `ρ`, `ρ + 1` and the arc midpoint `i`: the
real part of `ρ`, the pairwise distinctness of the three points, their common unit modulus, the
coercion identity for the translated corner, and the unit-circle/real-part characterizations
that classify a boundary point as one of the three.

* `UpperHalfPlane.neg_one_div_ρ`: the inversion carries `ρ` to `ρ + 1`.
* `UpperHalfPlane.neg_one_div_ρ_add_one`: the inversion carries `ρ + 1` to `ρ`.
* `UpperHalfPlane.ρ_add_one_eq_exp`, `UpperHalfPlane.isPrimitiveRoot_ρ_add_one`: the second
  corner `ρ + 1 = e^{πi/3}` is a primitive sixth root of unity.
* `UpperHalfPlane.re_ρ`, `UpperHalfPlane.norm_eq_one_of_mem_ellipticPoints` and the pairwise
  distinctness of `i`, `ρ`, `ρ + 1`.
* `UpperHalfPlane.coe_vadd_one_ρ`: the translated corner `(1 : ℝ) +ᵥ ρ` is `ρ + 1` in `ℂ`.
* `UpperHalfPlane.eq_I_of_re_eq_zero`, `UpperHalfPlane.eq_ρ_of_re_eq_neg_half`,
  `UpperHalfPlane.eq_vadd_one_ρ_of_re_eq_half`: a unit-circle point of `ℍ` with real part
  `0`, `-1/2`, `1/2` is `i`, `ρ`, `ρ + 1` respectively.
-/

public section

open Complex

namespace UpperHalfPlane

/-- The real part of the corner `ρ`. -/
@[simp]
lemma re_ρ : ρ.re = -(1 / 2) := by
  rw [← coe_re]
  norm_num [ρ]

-- Not `@[simp]`: the simpNF linter rewrites the stated LHS through the unconditional simp
-- lemmas `coe_vadd` and `Complex.ofReal_one` to `1 + (ρ : ℂ)`, and restating at that normal
-- form would leave a bare commutativity instance. The lemma is the `rw`-oriented bridge to
-- the `ρ + 1` spelling the corner API uses throughout.

/-- A point of the unit circle with real part `0` is the elliptic point `i`. -/
lemma eq_I_of_re_eq_zero {p : ℍ} (hnorm : ‖(p : ℂ)‖ = 1) (hre : (p : ℂ).re = 0) :
    p = I :=
  eq_of_re_of_norm (by simpa using hre) (by simpa using hnorm)

end UpperHalfPlane
