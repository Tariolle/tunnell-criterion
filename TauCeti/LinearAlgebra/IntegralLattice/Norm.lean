/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.LinearAlgebra.BilinearForm.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Radical
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
The norm of a vector in an integral lattice is its self-pairing under the lattice bilinear form.
On lattice vectors this rational value has a canonical integral lift, the integral norm.

This file develops the rational and integral norm quadratic forms, their basic properties and
polarization identities, and the set of lattice vectors having a prescribed norm. An
integral-lattice isometry induces an isometry equivalence of the rational norm forms and preserves
the integral norm on the carrier.

* `TauCeti.IntegralLattice.norm`: the rational quadratic form on ambient vectors.
* `TauCeti.IntegralLattice.integralNorm`: the induced integer quadratic form on lattice vectors.
* `TauCeti.IntegralLattice.normParity`: the integral norm modulo two as an additive character.
* `TauCeti.IntegralLattice.vectorsOfNorm`: the lattice vectors of a specified rational norm.

* `TauCeti.IntegralLattice.norm_apply`: evaluating the rational norm yields self-pairing.
* `TauCeti.IntegralLattice.nondegenerate_norm`: the rational norm of a nondegenerate lattice is
  nondegenerate.
* `TauCeti.IntegralLattice.isNondegenerate_of_anisotropic`: a lattice with anisotropic rational
  norm form is nondegenerate.
* `TauCeti.IntegralLattice.integralNorm_apply`: evaluating the integral norm yields
  integral self-pairing.
* `TauCeti.IntegralLattice.integralNorm_cast`: the integral norm recovers the rational norm in `ℚ`.
* `TauCeti.IntegralLattice.exists_integralNorm_ne_zero`: a nondegenerate lattice in a nonzero
  space has a vector of nonzero norm.
* `TauCeti.IntegralLattice.Isometry.normIsometryEquiv`: the norm-form isometry induced by a lattice
  isometry.
* `TauCeti.IntegralLattice.norm_add`: polarization identity for the rational norm.
* `TauCeti.IntegralLattice.norm_sub`: subtractive polarization identity for the rational norm.
* `TauCeti.IntegralLattice.integralNorm_add`: polarization identity for the integral norm.
* `TauCeti.IntegralLattice.integralNorm_sub`: subtractive polarization identity for the integral
  norm.
* `TauCeti.IntegralLattice.mem_vectorsOfNorm_intCast`,
  `TauCeti.IntegralLattice.mem_vectorsOfNorm_natCast`, and
  `TauCeti.IntegralLattice.mem_vectorsOfNorm_one_iff`: characterization of integer-norm vectors.

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.1.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

namespace TauCeti

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable {W : Type v} [AddCommGroup W] [Module ℚ W]

namespace IntegralLattice

/-! ## Norms -/

/-- The rational quadratic form on ambient vectors given by self-pairing. -/
def norm (L : IntegralLattice V) : QuadraticForm ℚ V := L.form.toQuadraticMap

-- The evaluation and negation identities below remain explicit rewrite lemmas. Registering them
-- with `simp` makes the specialized cast, zero, and scaling rules fail the `simpNF` linter.

/-- Evaluating the rational norm of an ambient vector yields its self-pairing. -/
theorem norm_apply (L : IntegralLattice V) (x : V) : L.norm x = L.form x x :=
  LinearMap.BilinMap.toQuadraticMap_apply L.form x

/-- The canonical integer quadratic form induced on the lattice carrier. -/
noncomputable def integralNorm (L : IntegralLattice V) : QuadraticForm ℤ L :=
  L.integralForm.toQuadraticMap

/-- Evaluating the integral norm of a lattice vector yields its integral self-pairing. -/
theorem integralNorm_apply (L : IntegralLattice V) (x : L) :
    L.integralNorm x = L.integralForm x x :=
  LinearMap.BilinMap.toQuadraticMap_apply L.integralForm x

namespace Isometry

variable {L : IntegralLattice V} {M : IntegralLattice W}

/-- An integral-lattice isometry, regarded as an isometry equivalence of the associated rational
norm forms. -/
def normIsometryEquiv (e : Isometry L M) : L.norm.IsometryEquiv M.norm where
  toLinearEquiv := e
  map_app' x := e.toIsometryEquiv.map_app x x

/-- An integral-lattice isometry preserves the rational norm. -/
@[simp]
theorem norm_apply (e : Isometry L M) (x : V) : M.norm (e x) = L.norm x :=
  e.normIsometryEquiv.map_app x

end Isometry

/-- The integral norm recovers the rational norm after coercion to `ℚ`. -/
@[simp]
theorem integralNorm_cast (L : IntegralLattice V) (x : L) :
    (L.integralNorm x : ℚ) = L.norm x := by
  simpa only [integralNorm_apply, norm_apply] using L.integralForm_cast x x

/-- The rational norm of zero is zero. -/
@[simp]
theorem norm_zero (L : IntegralLattice V) : L.norm 0 = 0 :=
  L.norm.map_zero

/-- Polarization of the norm using symmetry of the lattice form. -/
theorem norm_add (L : IntegralLattice V) (x y : V) :
    L.norm (x + y) = L.norm x + L.norm y + 2 * L.form x y := by
  simp only [norm_apply]
  exact L.isSymm.apply_add_self x y

/-- The integral norm of zero is zero. -/
@[simp]
theorem integralNorm_zero (L : IntegralLattice V) : L.integralNorm 0 = 0 :=
  L.integralNorm.map_zero

/-- Scaling a lattice vector by an integer scales its integral norm by the square. -/
@[simp]
theorem integralNorm_zsmul (L : IntegralLattice V) (a : ℤ) (x : L) :
    L.integralNorm (a • x) = a ^ 2 * L.integralNorm x := by
  rw [QuadraticMap.map_smul, smul_eq_mul, pow_two]

/-- Integral polarization of the norm. -/
theorem integralNorm_add (L : IntegralLattice V) (x y : L) :
    L.integralNorm (x + y) =
      L.integralNorm x + L.integralNorm y + 2 * L.integralForm x y := by
  simp only [integralNorm_apply]
  exact L.isSymm_integralForm.apply_add_self x y

/-! ## Vectors of prescribed norm -/

/-- The lattice vectors having the prescribed rational norm. -/
def vectorsOfNorm (L : IntegralLattice V) (n : ℚ) : Set L := {x | L.norm x = n}

/-- Membership condition for `vectorsOfNorm`. -/
@[simp]
theorem mem_vectorsOfNorm {L : IntegralLattice V} {n : ℚ} {x : L} :
    x ∈ L.vectorsOfNorm n ↔ L.norm x = n := Iff.rfl

-- This membership transport is not registered with `simp`: `mem_vectorsOfNorm`,
-- `coe_carrierEquiv_apply`, and `Isometry.norm_apply` already prove it, so tagging it fails the
-- `simpNF` linter.

/-- **A nondegenerate lattice in a nonzero space has a vector of nonzero norm.** -/
theorem exists_integralNorm_ne_zero (L : IntegralLattice V) [L.IsNondegenerate] [Nontrivial V] :
    ∃ x : L, L.integralNorm x ≠ 0 := by
  by_contra! h
  -- Otherwise the form vanishes on the lattice by polarization, hence on its rational span.
  have hnorm (x : L) : L.norm x = 0 := by
    rw [← integralNorm_cast, h x, Int.cast_zero]
  have hform (x y : L) : L.form x y = 0 := by
    have hxy := L.norm_add x y
    rw [← Submodule.coe_add, hnorm, hnorm, hnorm] at hxy
    linarith
  have hzero : L.form = 0 := LinearMap.BilinForm.ext_basis L.rationalBasis fun i j ↦ by
    rw [rationalBasis_apply, rationalBasis_apply, hform, LinearMap.zero_apply,
      LinearMap.zero_apply]
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (L.form_nondegenerate.1 v fun w ↦ by rw [hzero, LinearMap.zero_apply,
    LinearMap.zero_apply])

end IntegralLattice

end TauCeti
