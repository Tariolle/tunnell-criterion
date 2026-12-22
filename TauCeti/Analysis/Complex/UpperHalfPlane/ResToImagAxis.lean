/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Geometry.Manifold.Notation
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Backport.Patch.Mathlib.Analysis.Analytic.Order
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
The Mellin transform computing the completed L-function of a modular form integrates the
form along the positive imaginary axis: Mathlib's `CuspForm.Λ_eq_mellin` reads
`Λ hk f = mellin (fun t ↦ f (ofComplex (I * t)))` for a cusp form. This file names that
restriction,
`resToImagAxis F t = F (i t)` for `t > 0` (and `0` otherwise, since `i t ∈ ℍ` fails for
`t ≤ 0`), for an arbitrary `F : ℍ → ℂ`.

The three predicates `RealOnImagAxis`, `PosOnImagAxis` and `EventuallyPosOnImagAxis` record
that the restriction is real-valued, real and positive, or real and eventually positive along
`atTop`. `RealOnImagAxis` is closed under constants, negation, addition, subtraction,
multiplication, multiplication by a real scalar, and natural powers; the two positivity
predicates are closed under the operations that preserve strict positivity —
positive constants, addition, multiplication, multiplication by a positive real scalar, and
natural powers — but not under negation or subtraction. The closure lemmas are tagged
`@[fun_prop]`, except `PosOnImagAxis.const` and `EventuallyPosOnImagAxis.const`, whose
constant is not determined by the goal.

* `UpperHalfPlane.resToImagAxis`: the restriction `t ↦ F (i t)`, extended by `0` on `t ≤ 0`.
* `UpperHalfPlane.RealOnImagAxis`, `PosOnImagAxis`, `EventuallyPosOnImagAxis`: the restriction
  is real-valued, positive, or eventually positive along `atTop`.

* `UpperHalfPlane.resToImagAxis_of_pos`, `resToImagAxis_of_nonpos`: the characteristic
  equations of the restriction.
* `UpperHalfPlane.resToImagAxis_zero`, `_add`, `_neg`, `_sub`, `_mul`, `_smul`: the
  restriction commutes with the pointwise operations, unconditionally.
* `UpperHalfPlane.differentiableAt_resToImagAxis`: the restriction is real-differentiable at
  `t > 0` when `F ∘ ofComplex` is, and `differentiableAt_resToImagAxis_of_mDiffAt`: the same
  from manifold differentiability at the corresponding point.
* `UpperHalfPlane.tendsto_ofComplex_I_mul_atTop_atImInfty`: `i t → i∞` as `t → ∞`, and
  `Asymptotics.IsBigO.resToImagAxis`: an asymptotic bound at `i∞` restricts to a bound on the
  imaginary axis at `+∞`.
* `UpperHalfPlane.isBigO_aeval_num_denom`: along the imaginary axis, a polynomial in the
  numerator and denominator of a Möbius transformation grows at most polynomially.

Ported from the AINTLIB `LeanModularForms` project
(`LeanModularForms/Modularforms/ResToImagAxis.lean`, Chris Birkbeck,
<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>), with the
`Function.resToImagAxis` dot-notation alias dropped in favour of the single definition, the
repeated unfolding replaced by `resToImagAxis_of_pos`, and eventual positivity phrased with
the `atTop` filter. The slash-action behaviour of the restriction, the one modular-forms
statement of the source file, lives in
`TauCeti/NumberTheory/ModularForms/ResToImagAxis.lean`.
-/

public section

open Complex Filter Topology

open scoped Manifold

namespace UpperHalfPlane

/-- The restriction of `F : ℍ → ℂ` to the positive imaginary axis, `t ↦ F (i t)`. Since
`i t` lies in `ℍ` only for `t > 0`, the restriction is extended by `0` on `t ≤ 0`. -/
noncomputable def resToImagAxis (F : ℍ → ℂ) : ℝ → ℂ :=
  fun t ↦ if ht : 0 < t then F ⟨Complex.I * t, by simpa using ht⟩ else 0

/-- The characteristic equation of `resToImagAxis` on its domain of interest. -/
@[simp]
theorem resToImagAxis_of_pos (F : ℍ → ℂ) {t : ℝ} (ht : 0 < t) :
    resToImagAxis F t = F ⟨Complex.I * t, by simpa using ht⟩ := dite_eq_left ht

/-- Off the positive axis the restriction is `0` by convention. -/
@[simp]
theorem resToImagAxis_of_nonpos (F : ℍ → ℂ) {t : ℝ} (ht : t ≤ 0) :
    resToImagAxis F t = 0 := dite_eq_right (not_lt.mpr ht)

/-! ### The restriction commutes with the pointwise operations

Each identity is unconditional in `t`: off the positive axis both sides are `0`.
-/

/-- The restriction commutes with scalar multiplication, by any scalar acting on `ℂ` and
fixing `0` (in particular complex, real and rational scalars). The scalar generality follows
Mathlib's `Set.indicator_const_smul` and `Function.extend_smul`. -/
@[simp]
theorem resToImagAxis_smul {α : Type*} [SMulZeroClass α ℂ] (c : α) (F : ℍ → ℂ) :
    resToImagAxis (c • F) = c • resToImagAxis F := by
  funext t
  rcases le_or_gt t 0 with ht | ht <;> simp [resToImagAxis_of_pos, resToImagAxis_of_nonpos, ht]

/-! ### Behaviour at `i∞` -/

/-! ### Real-valuedness, positivity, and eventual positivity -/

/-! ### Differentiability -/

/-! ### Real-valuedness is preserved by the algebraic operations -/

namespace RealOnImagAxis

end RealOnImagAxis

/-! ### Positivity is preserved by the algebraic operations -/

namespace PosOnImagAxis

end PosOnImagAxis

/-! ### Eventual positivity is preserved by the algebraic operations -/

namespace EventuallyPosOnImagAxis

end EventuallyPosOnImagAxis

end UpperHalfPlane
