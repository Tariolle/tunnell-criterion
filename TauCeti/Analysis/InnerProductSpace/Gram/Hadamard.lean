/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.LinearAlgebra.Matrix.Block
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.Data.Fin.Tuple.Sort
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Rank
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
Hadamard's inequality bounds the volume spanned by a finite family of vectors by the product of
their lengths, with equality if and only if some vector is zero or the vectors are pairwise
orthogonal. This file proves both the inequality and its equality case over an `RCLike` field `𝕜`:

* In coordinates: for an orthonormal basis `b` of `E` indexed by a finite type `ι` and any family
  `v : ι → E`, `‖b.toBasis.det v‖ ≤ ∏ i, ‖v i‖`. The Gram–Schmidt orthonormal basis `e` of `v`
  makes the coordinate matrix of `v` triangular, so `e.toBasis.det v = ∏ i, ⟪e i, v i⟫`, and
  `b.toBasis.det e` has norm one.
* For Gram matrices: for any finite family `v` in an inner product space, which need not be
  finite-dimensional, `det (gram 𝕜 v) ≤ ∏ i, ‖v i‖ ^ 2` for the order of `ComplexOrder`. Since
  that order compares only elements with equal imaginary parts, the bound also says that the
  Gram determinant is real. Its nonnegativity is Mathlib's `Matrix.PosSemidef.det_nonneg` applied
  to `Matrix.posSemidef_gram`. A dependent family has Gram determinant zero, and an independent
  family is a basis of its span, where the Gram determinant is the squared norm of a coordinate
  determinant.
* For square matrices: the rows of `A : Matrix ι ι 𝕜`, read in `EuclideanSpace 𝕜 ι`, have Gram
  determinant `‖det A‖ ^ 2`, and `‖det A‖ ≤ ∏ i, ‖A i‖`, the classical Hadamard inequality.
* In logarithmic form: the real part of the Gram determinant is positive exactly for an
  independent family, and then its logarithm is at most `∑ i, 2 log ‖v i‖`.

These bounds control the covolume of a lattice by the lengths of its generators, as in the
Gram/covolume calculation of J.-M. Couveignes, *Enumerating number fields*, Ann. of Math. 192
(2020), §3.

* `OrthonormalBasis.norm_det_eq`: `‖b.toBasis.det v‖` is independent of the choice of orthonormal
  basis `b`.
* `OrthonormalBasis.norm_det_le_prod_norm`, `OrthonormalBasis.norm_det_eq_prod_norm_iff`:
  Hadamard's inequality for the coordinate determinant in an orthonormal basis, and its equality
  case (some vector is zero or the vectors are pairwise orthogonal). For vectors in the closed unit
  ball, equality with `1` characterizes orthonormal families
  (`OrthonormalBasis.norm_det_eq_one_iff_orthonormal`).
* `OrthonormalBasis.det_gram_eq_norm_det_sq`: the Gram determinant of a family is the squared
  norm of its coordinate determinant in an orthonormal basis.
* `Matrix.ofReal_re_det_gram`, `Matrix.re_det_gram_nonneg`: the Gram determinant is real, with
  nonnegative real part. These specialise `Matrix.IsHermitian.ofReal_re_det` and
  `Matrix.PosSemidef.re_det_nonneg`.
* `Matrix.det_gram_le_prod_norm_sq`, `Matrix.re_det_gram_le_prod_norm_sq`,
  `Matrix.det_gram_eq_prod_norm_sq_iff`, `Matrix.re_det_gram_eq_prod_norm_sq_iff`,
  `Matrix.det_gram_eq_one_iff_orthonormal`: Hadamard's inequality and its equality case for Gram
  determinants, in `ComplexOrder`, for the real part, and on the closed unit ball.
* `Matrix.re_det_gram_le_pow`: the uniform form, `re (det (gram 𝕜 v)) ≤ D ^ card ι` when every
  `‖v i‖ ^ 2 ≤ D`.
* `Matrix.re_det_gram_pos_iff`, `Matrix.det_gram_pos_iff`: the Gram determinant is positive
  exactly for a linearly independent family.
* `Matrix.log_re_det_gram_le`, `Matrix.log_det_gram_le`: Hadamard's inequality on the logarithmic
  scale, `log (det (gram 𝕜 v)) ≤ ∑ i, 2 log ‖v i‖` for an independent family.
* `Matrix.det_gram_toLp_eq_norm_det_sq`, `Matrix.det_gram_toLp_eq_det_sq`: the Gram determinant of
  the rows of a square matrix is the squared norm of its determinant.
* `Matrix.norm_det_le_prod_norm_toLp`, `Matrix.abs_det_le_prod_norm_toLp`,
  `Matrix.norm_det_eq_prod_norm_toLp_iff`, `Matrix.abs_det_eq_prod_norm_toLp_iff`: Hadamard's
  inequality and its equality case for a square matrix, in terms of the Euclidean rows.

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, second edition, Cambridge University Press,
  2013, Theorem 7.8.1.
* M. Waldschmidt, *Diophantine approximation on linear algebraic groups*, Grundlehren der
  mathematischen Wissenschaften 326, Springer, 2000, proof of Lemma 3.25, p. 101.
-/

public section

open Module Submodule
open scoped InnerProductSpace ComplexOrder

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι]

namespace OrthonormalBasis

/-- The Gram determinant of a family `v` is the squared norm of its determinant in the
coordinates of an orthonormal basis. -/
theorem det_gram_eq_norm_det_sq (b : OrthonormalBasis ι 𝕜 E) (v : ι → E) :
    (Matrix.gram 𝕜 v).det = (‖b.toBasis.det v‖ : 𝕜) ^ 2 := by
  rw [Matrix.gram_eq_conjTranspose_mul b, Matrix.det_mul, Matrix.det_conjTranspose,
    RCLike.star_def, RCLike.conj_mul, Module.Basis.det_apply]
  have hM : b.toBasis.toMatrix v = Matrix.of fun i j ↦ b.repr (v j) i := by
    ext; simp [Module.Basis.toMatrix_apply]
  rw [hM]

end OrthonormalBasis

namespace Matrix

end Matrix

namespace OrthonormalBasis

end OrthonormalBasis

namespace Matrix

end Matrix
