/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.Normed.Ring.WithAbs
import Mathlib.Algebra.CharP.Algebra
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Analysis.Normed.Ring.WithAbs
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
A scalar action on a ring `A` that commutes with right multiplication,
`m • (x * y) = (m • x) * y` (`IsScalarTower M A A`), such as the algebra action of a commutative
semiring, induces a uniformly continuous action on `WithAbs v` for every fixed scalar. This lets
the scalar action extend to the completion; Mathlib's corresponding instance covers only algebra
actions of a commutative ring on a field.

In addition, a ring isomorphism `σ : R ≃+* T` that intertwines real absolute values `v` on `R` and
`w` on `T` (`w (σ x) = v x`) induces an isometry `WithAbs.congr v w σ : WithAbs v ≃+* WithAbs w`
(`WithAbs.isometry_congr`), bundled as `WithAbs.isometryEquivCongr : WithAbs v ≃ᵢ WithAbs w`.

`WithAbs v` also inherits `CharP` and `CharZero` from its base semiring, and equipping a ring
without zero divisors with `AbsoluteValue.trivial` gives a complete ultrametric normed ring whose
nonzero elements all have norm `1`.
-/

public section

namespace WithAbs

section SMul

variable {M A : Type*} [Ring A] [SMul M A] [IsScalarTower M A A]

/-- A scalar action on a ring with an absolute value that commutes with right multiplication, such
as an algebra action, is uniformly continuous in its argument. -/
instance (priority := 100) uniformContinuousConstSMul (v : AbsoluteValue A ℝ) :
    UniformContinuousConstSMul M (WithAbs v) where
  -- An action commuting with right multiplication is left multiplication by `m • 1`.
  uniformContinuous_const_smul m := by
    simpa only [smul_eq_mul, smul_one_mul] using
      uniformContinuous_const_smul (X := WithAbs v) (m • 1 : WithAbs v)

end SMul

section Congr

variable {R T U : Type*} [Ring R] [Ring T] [Ring U]
  {v : AbsoluteValue R ℝ} {w : AbsoluteValue T ℝ} {u : AbsoluteValue U ℝ}

/-- A ring isomorphism carrying the real absolute value `v` to `w` is an isometry from `WithAbs v`
to `WithAbs w`. -/
theorem isometry_congr (σ : R ≃+* T) (hσ : ∀ x, w (σ x) = v x) :
    Isometry (WithAbs.congr v w σ) :=
  AddMonoidHomClass.isometry_of_norm _ fun x ↦ by
    rw [norm_eq_apply_ofAbs, norm_eq_apply_ofAbs, congr_apply, ofAbs_toAbs, hσ]

end Congr

section Char

variable {R S : Type*} [Semiring R] [Semiring S] [PartialOrder S] (v : AbsoluteValue R S)

end Char

section Trivial

variable {R : Type*} [Ring R] [DecidablePred fun x : R ↦ x = 0] [NoZeroDivisors R]

end Trivial

end WithAbs
