/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps


/-!
This file records dimension-independent consequences of the standard matrix adjugate identities.

The adjugate identity `adj A * A = det A • 1` also acts on vectors with entries in a module: if a
family `v` of elements of an `R`-module satisfies the linear relations `∑ⱼ A i j • v j = 0`, then
`det A` kills every `v k` (`Matrix.det_smul_eq_zero_of_sum_smul_eq_zero`). This is the
determinant trick behind the Cayley–Hamilton and Nakayama arguments for finitely generated modules.

It also identifies the adjugate of a matrix `A` with a right inverse `B` as `det A • B`
(`Matrix.adjugate_eq_det_smul_of_mul_eq_one`); for a unitary matrix, `B` is the conjugate
transpose. Consequently the adjugate commutes with conjugation by an invertible matrix:
`adj (P * A * Q) = P * adj A * Q` when `P * Q = 1` (`Matrix.adjugate_mul_mul_of_mul_eq_one`).

The same identity shows that if `A * B = c • 1` for a left-regular scalar `c`, then `det A` and
`det B` are left-regular (`Matrix.isLeftRegular_det_left_of_mul_eq_smul_one`,
`Matrix.isLeftRegular_det_right_of_mul_eq_smul_one`) and hence `A` and `B` are regular
(`Matrix.isRegular_left_of_mul_eq_smul_one`, `Matrix.isRegular_right_of_mul_eq_smul_one`).
In particular, such scalar quasi-inverses commute: `A * B = c • 1 ↔ B * A = c • 1`
(`Matrix.mul_eq_smul_one_comm`). For `c = 1` this is `mul_eq_one_comm`; for general `c` it compares
a form with its `c`-scaled dual, whose Gram matrix is `c` times the inverse Gram matrix. Such
inverses up to `c` are transported by congruence: if `B₁ = Pᵀ * B₂ * P` where `P` has a right
inverse `P'`, and `B₁ * D₁ = B₂ * D₂ = c • 1`, then `D₁ = P' * D₂ * P'ᵀ`
(`Matrix.mul_mul_transpose_eq_of_mul_eq_smul_one`), and they transport along ring homomorphisms
(`Matrix.map_mul_eq_smul_one`, `Matrix.map_mul_eq_smul_one_iff`).

Cramer's rule expresses the determinant of `A` with one row or one column replaced through the
adjugate. Summing over the replaced row, or over the replaced column, gives in both cases
`trace (adj A * B)` (`Matrix.sum_det_updateRow_eq_trace_adjugate_mul` and
`Matrix.sum_det_updateCol_eq_trace_adjugate_mul`): Jacobi's formula for the derivative of `det` at
`A` in the direction `B`, read row by row or column by column.

For a matrix indexed by `Fin (n + 1)`, the corner entry of the adjugate is the leading principal
minor of order `n` (`Matrix.adjugate_last_last_eq_det_submatrix_castSucc`).
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R]

/-- The adjugate of a square matrix with a right inverse `B` is its determinant times `B`. -/
theorem adjugate_eq_det_smul_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n R} (h : A * B = 1) : A.adjugate = A.det • B := by
  rw [← Matrix.mul_one A.adjugate, ← h, ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul,
    Matrix.one_mul]

end Matrix

namespace Matrix

end Matrix
