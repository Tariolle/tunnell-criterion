/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup


/-!
The diagonal torus of `SL_n` is the preimage of the diagonal torus of `GL_n`. A unit in a
commutative ring also defines a determinant-one diagonal matrix by placing the unit and its
inverse in two distinct diagonal positions. This generalizes Mathlib's field-valued
`Matrix.SpecialLinearGroup.diag2n` construction. The coordinate-separation predicate records
whether determinant-one diagonal matrices can distinguish every pair of coordinate lines;
a unit whose square is not one supplies such separation.

* `Matrix.SpecialLinearGroup.diag2nUnit`: the two-coordinate diagonal matrix attached to a unit.
* `Matrix.SpecialLinearGroup.diagonalTorus`: the diagonal torus of `SL_n`.
* `Matrix.SpecialLinearGroup.apply_self_ne_zero_of_mem_diagonalTorus`: the diagonal entries of an
  element of the diagonal torus are nonzero.
* `Matrix.SpecialLinearGroup.DiagonalTorusSeparatesCoordinates`: coordinate separation by the torus.
* `Matrix.SpecialLinearGroup.diagonalTorusSeparatesCoordinates_of_exists_sq_ne_one`: a sufficient
  condition for coordinate separation over a commutative ring.
* `Matrix.GeneralLinearGroup.exists_toGL_mul_eq`: every invertible matrix is a determinant-one
  matrix times a diagonal matrix.
* `Matrix.GeneralLinearGroup.slFactor`: in rank two, the explicit determinant-one factor `g` of
  `γ = g diag(1, det γ)` (`Matrix.GeneralLinearGroup.toGL_slFactor_mul_diagGL`).
* `Matrix.SpecialLinearGroup.map_diag2nUnit`: naturality under a ring homomorphism.
* `Matrix.SpecialLinearGroup.diag2nUnit_decompose`: a two-coordinate unit diagonal matrix is a
  product of six transvections.
* `Matrix.SpecialLinearGroup.diag2n_decompose`: a two-coordinate diagonal matrix over a field is
  a product of six transvections.

The definition of `diag2nUnit` and its determinant proof generalize and are adapted from Mathlib's
`Matrix.SpecialLinearGroup.diag2n`.
-/

public section

namespace TauCeti

universe u v w

noncomputable section

/-- The determinant-one diagonal matrix with a unit in position `i`, its inverse in position
`j`, and ones in every other position. This generalizes Mathlib's
`Matrix.SpecialLinearGroup.diag2n`; the determinant proof is adapted from that construction. -/
noncomputable def _root_.Matrix.SpecialLinearGroup.diag2nUnit {R : Type u} [CommRing R]
    {m : Type v} [Fintype m] [DecidableEq m] {i j : m} (hij : i ≠ j)
    (a : Rˣ) : Matrix.SpecialLinearGroup m R :=
  ⟨Matrix.diagonal (fun r ↦
      if r = i then (a : R) else if r = j then ((a⁻¹ : Rˣ) : R) else 1), by
    rw [Matrix.det_diagonal]
    simp [Finset.prod_ite, hij.symm,
      Finset.card_eq_one (s := {r : m | r = i}).2 ⟨i, by grind⟩]⟩

/-- The matrix underlying `diag2nUnit` is its defining diagonal matrix. -/
@[simp]
theorem _root_.Matrix.SpecialLinearGroup.diag2nUnit_coe {R : Type u} [CommRing R]
    {m : Type v} [Fintype m] [DecidableEq m] {i j : m} (hij : i ≠ j) (a : Rˣ) :
    (Matrix.SpecialLinearGroup.diag2nUnit hij a).val = Matrix.diagonal (fun r ↦
      if r = i then (a : R) else if r = j then ((a⁻¹ : Rˣ) : R) else 1) :=
  by rw [Matrix.SpecialLinearGroup.diag2nUnit]

section slFactor

variable {R : Type u} [CommRing R]

end slFactor

end

end TauCeti

open Matrix TauCeti

namespace Matrix.SpecialLinearGroup

universe u

noncomputable section

variable {R : Type u} {n : ℕ} [CommRing R]

end

end Matrix.SpecialLinearGroup
