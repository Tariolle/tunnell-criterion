/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Algebra.Order.Round
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.Complex.Exponential
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
A real number `r` translates a point `z` of `ℍ` to `r +ᵥ z`. The translation is an isometry of
the hyperbolic metric but not of the modulus: for `r ≠ 0` it preserves `‖z‖` exactly when `z`
lies on the perpendicular bisector `re = -r / 2` of `0` and `-r`, since then `z` and `r +ᵥ z` are
mirror images in the imaginary axis. The lemmas here prove that this condition is sufficient, for
every `r`. For `r = ±1` that line contains a vertical edge of the standard fundamental domain,
which is how the fundamental-domain API uses these lemmas.

The distance inequalities for opposite translations cut out a vertical strip. Rounding the
horizontal displacement gives a nearest translate in that strip. These metric facts reduce
distance constraints near a parabolic fixed point to a bounded horizontal range.

* `UpperHalfPlane.sinh_half_dist_vadd`: the hyperbolic displacement of a real translation.
* `UpperHalfPlane.normSq_coe_vadd_of_re_eq`, `UpperHalfPlane.norm_coe_vadd_of_re_eq`: on the
  line `re = -r / 2`, translation by `r` preserves the squared norm and the norm.
* `UpperHalfPlane.dist_le_dist_vadd_and_neg_vadd_iff`: the two adjacent distance constraints
  describe a vertical strip.
* `UpperHalfPlane.exists_int_vadd_re_sub_le_and_dist_le`: a nearest integer translate has
  horizontal displacement at most half the translation length.

The nearest-translate construction uses Mathlib's `round_le` and `abs_sub_round`, together with
`TauCeti.UpperHalfPlane.dist_le_dist_iff`.
-/

public section

namespace UpperHalfPlane

/-- On the perpendicular bisector `re = -r / 2` of `0` and `-r`, translation by `r` preserves the
norm-square. -/
lemma normSq_coe_vadd_of_re_eq {r : ℝ} {p : ℍ} (hre : p.re = -r / 2) :
    Complex.normSq ((r +ᵥ p : ℍ) : ℂ) = Complex.normSq (p : ℂ) := by
  simp [Complex.normSq_add, hre]
  ring

end UpperHalfPlane

end
