/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import Mathlib.Algebra.Group.Even
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
Mathlib's `Matrix.toBilin'` reads a square matrix `M` over a commutative semiring `R` as the
bilinear form `(x, y) ↦ xᵀ M y` on `n → R`. This file records facts about these forms that
Mathlib lacks. The identity matrix gives the standard form `∑ i, x i * y i`, which takes the value
`1` on every standard basis vector, so over a nontrivial `R` it is alternating only when the index
type is empty (over the trivial semiring `1 = 0` and every form is alternating). Since the identity
matrix is symmetric and invertible, the standard form over a nontrivial `R` is in every positive
dimension a nondegenerate symmetric form that is not alternating, the model for the orthonormal
normal form of such forms.

In the other direction, `LinearMap.BilinForm.toMatrix` reads a bilinear form in a basis as its
Gram matrix. For a nondegenerate form, the Gram matrix in the `B`-dual basis is the inverse
transpose of the Gram matrix in the original basis; for a symmetric form it is the inverse Gram
matrix, which is how the dual of a lattice is described in coordinates. The `B`-dual basis itself
is obtained from the original basis by the inverse Gram matrix. Likewise, the
coordinates of a vector are recovered from its pairings with the basis vectors through the inverse
Gram matrix.

The Gram matrix of a family of vectors that is not a basis is used in the same way. A family whose
Gram matrix is `c` times a matrix of unit determinant, for a non-zero-divisor `c`, is a basis of
its span. An isometry `Matrix.toBilin' G ≅ Matrix.toBilin' G'` turns a family with Gram matrix `G`
into one with Gram matrix `G'` and the same span, and the Gram determinant of the span of two
orthogonal such families is determined up to squares by their Gram matrices.

Gram determinants transform by the square of the coordinate-map determinant, and reindexing a
basis does not change them. Consequently, the Gram determinants of equivalent bilinear forms, in
any finite bases, differ by the square of a unit and their product is a square, without symmetry
or nondegeneracy assumptions. A linear map that carries one symmetric form to another only modulo
`a * r`, with `2 ∣ r`, still relates the two Gram determinants: a square times the determinant
of the target form equals a factor in `1 + 2rR` times the determinant of the source form,
provided the source form has a Gram matrix `G` with a partner `H` satisfying `G * H = a • 1` and a
parity condition holds.

Pullback along a rectangular matrix preserves alternation over a commutative semiring. Over a
commutative ring, alternation is equivalent to skew-symmetry together with a zero diagonal;
the diagonal condition remains necessary in characteristic two. In a basis, the Gram matrix of an
alternating form is `Z - Zᵀ`, with `Z` its strictly upper triangular part.

A ring homomorphism `f` carries the value of `Matrix.toBilin' A` at `v` and `w` to the value of
`Matrix.toBilin' (A.map f)` at `f ∘ v` and `f ∘ w`; this computes scalar extensions of forms given
by a Gram matrix.

* `RingHom.map_toBilin'_apply`: a ring homomorphism commutes with evaluating the form of a matrix.
* `Matrix.isAlt_toBilin'_transpose_mul_mul`: rectangular pullback preserves alternation.
* `Matrix.sum_sum_transpose_mul_mul_apply_mul`: a bilinear map summed against the entries of
  `Wᵀ A W` on vectors `eₖ` is the bilinear map summed against the entries of `A` on the vectors
  `∑ₖ Wᵢₖ eₖ`.
* `Matrix.isAlt_toBilin'_iff`: alternation is skew-symmetry and a zero diagonal over any
  commutative ring.
* `Matrix.isAlt_toBilin'_one_iff`: for `R` nontrivial, the standard form on `n → R` is alternating
  exactly when `n` is empty.
* `Matrix.toBilin_apply_basis`, `Matrix.toBilin_one_apply`, `Matrix.nondegenerate_toBilin_one`,
  `Matrix.toBilin_one_apply_self_nonneg`: evaluation on basis vectors, coordinate dot-product
  formula, nondegeneracy, and diagonal nonnegativity for the identity-matrix form in a finite basis.
* `TauCeti.isUnit_det_hyperbolic`: the hyperbolic plane `!![0, 1; 1, 0]` is unimodular over every
  commutative ring.
* `LinearMap.BilinForm.toMatrix_dualBasis`: the Gram matrix of a nondegenerate form in a `B`-dual
  basis is the inverse transpose of its Gram matrix in the original basis.
* `LinearMap.BilinForm.det_toMatrix_dualBasis_mul_det_toMatrix`: the Gram determinants of a
  nondegenerate form in a basis and in its `B`-dual basis are inverse to each other.
* `LinearMap.BilinForm.dualBasis_apply_eq_sum_inv_toMatrix_smul`: the `B`-dual basis is obtained
  from the basis by the inverse Gram matrix.
* `LinearMap.BilinForm.Nondegenerate.repr_eq_sum_inv_toMatrix₂_mul_apply`: the coordinates of a
  vector in a basis are its pairings with the basis, contracted against the inverse Gram matrix.
* `LinearMap.BilinForm.separatingLeft_of_toMatrix_mul_eq_smul`: over a domain, a form whose Gram
  matrix has a right inverse up to a nonzero scalar is nondegenerate.
* `LinearMap.BilinForm.toMatrix_collectedBasis`: the Gram matrix of a form in a basis collected
  from a pairwise orthogonal internal direct sum is block diagonal, with the Gram matrices of the
  summands as blocks.
* `LinearMap.BilinForm.exists_basis_toMatrix_mul_toMatrix_eq_smul_of_isInternal`: Gram matrices
  of two forms on the summands of an orthogonal internal direct sum that multiply to `c • 1` give
  Gram matrices on the whole module with the same product; the same holds for the restrictions to
  the supremum of finitely many independent submodules
  (`LinearMap.BilinForm.exists_basis_restrict_biSup_toMatrix_mul_toMatrix_eq_smul`).
* `LinearMap.BilinForm.equivalent_iff_equivalent_of_toMatrix_mul_eq_smul`: if the Gram matrices of
  `B` and `D` in some basis multiply to `c • 1`, for a non-zero-divisor `c`, then `D` is determined
  up to isometry by `B` and conversely: such pairs `(B₁, D₁)` and `(B₂, D₂)` have `B₁ ≅ B₂` exactly
  when `D₁ ≅ D₂`. On a lattice `D` is the form `c B⁻¹`, read on the dual lattice, so this compares
  isometry classes of lattices with those of their `c`-scaled duals.
* `LinearMap.BilinForm.exists_toMatrix_eq_sub_transpose_of_isAlt`: an alternating form has a Gram
  matrix of the form `Z - Zᵀ`.
* `LinearMap.BilinForm.det_toMatrix_comp`, `LinearMap.BilinForm.det_toMatrix_eq_det_sq_mul_det`:
  the Gram determinant under a linear map and under a change of basis.
* `LinearMap.BilinForm.toMatrix_reindex`, `LinearMap.BilinForm.det_toMatrix_reindex`: reindexing
  a basis reindexes the Gram matrix and keeps its determinant.
* `LinearMap.BilinForm.Equivalent.exists_det_eq_unit_sq_mul_det`: equivalent forms have Gram
  determinants differing by a unit square, in any finite bases.
* `LinearMap.BilinForm.Equivalent.isSquare_det_mul_det`: hence the product of their Gram
  determinants is a square.
* `LinearMap.BilinForm.IsSymm.exists_sq_mul_det_toMatrix_eq_of_dvd_sub`: Gram determinants under
  an approximate isometry agree up to a square and a factor in `1 + 2rR`.
* `LinearMap.BilinForm.exists_span_range_eq_of_equivalent_toBilin'`: an isometry of Gram forms
  replaces a family by another of the prescribed Gram matrix with the same span.
* `LinearMap.BilinForm.exists_det_toMatrix_eq_of_eq_span`: the Gram determinant of the span of two
  orthogonal blocks; `LinearMap.BilinForm.isSquare_mul_det_mul_det_of_eq_span` compares it before
  and after one block is exchanged.
-/

public section

universe u

namespace RingHom

variable {R S n : Type*} [CommSemiring R] [CommSemiring S] [Fintype n] [DecidableEq n]

end RingHom

namespace Matrix

section BilinearAlternation

variable {R I J : Type*} [CommSemiring R] [DecidableEq I] [Fintype I]

end BilinearAlternation

section BilinearSum

end BilinearSum

section BilinearAlternationRing

variable {R I : Type*} [CommRing R] [DecidableEq I] [Fintype I]

end BilinearAlternationRing

end Matrix

namespace TauCeti

open Matrix

end TauCeti

namespace LinearMap.BilinForm

open Matrix Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]

/-- The Gram matrix of a nondegenerate bilinear form in the `B`-dual basis of `b` is the inverse of
the transpose of its Gram matrix in `b`. For a symmetric form this is the inverse Gram matrix. -/
theorem toMatrix_dualBasis (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) (b : Basis ι K V) :
    toMatrix (B.dualBasis hB b) B = (toMatrix b B)ᵀ⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  ext i j
  calc (toMatrix (B.dualBasis hB b) B * (toMatrix b B)ᵀ) i j
      = ∑ k, B (b j) (b k) • B (B.dualBasis hB b i) (B.dualBasis hB b k) := by
        simp only [Matrix.mul_apply, toMatrix_apply, transpose_apply, smul_eq_mul, mul_comm]
    _ = (1 : Matrix ι ι K) i j := by
        rw [sum_apply_smul_apply_dualBasis B hB b, apply_dualBasis_left, Matrix.one_apply]
        simp only [eq_comm]

/-- The Gram determinants of a nondegenerate bilinear form in a basis and in its `B`-dual basis
are inverse to each other. -/
theorem det_toMatrix_dualBasis_mul_det_toMatrix (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (b : Basis ι K V) : (toMatrix (B.dualBasis hB b) B).det * (toMatrix b B).det = 1 := by
  rw [toMatrix_dualBasis, det_nonsing_inv, det_transpose,
    Ring.inverse_mul_cancel _ (isUnit_iff_ne_zero.mpr ((nondegenerate_iff_det_ne_zero b).mp hB))]

section Domain

variable {R M n : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] [Fintype n]
  [DecidableEq n]

end Domain

section CollectedBasis

open LinearMap (BilinForm)

variable {R : Type*} [CommSemiring R]

end CollectedBasis

section Dual

open LinearMap (BilinForm)

variable {R M₁ M₂ ι κ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

end Dual

section Alternating

open LinearMap (BilinForm)

end Alternating

/-! ### Gram determinants -/

section GramDeterminant

open LinearMap (BilinForm)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M}

/-- Pulling back a bilinear form along a linear map multiplies its Gram determinant by the
square of the coordinate-map determinant. The source and target bases use the same arbitrary
finite index type; no symmetry or nondegeneracy is required. -/
theorem det_toMatrix_comp {N ι : Type*} [AddCommGroup N] [Module R N]
    [Fintype ι] [DecidableEq ι] (b : Basis ι R M) (c : Basis ι R N)
    (C : BilinForm R N) (f : M →ₗ[R] N) :
    ((C.comp f f).toMatrix b).det =
      (LinearMap.toMatrix b c f).det ^ 2 * (C.toMatrix c).det := by
  rw [toMatrix_comp c b, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- A change of basis multiplies the Gram determinant by the square of the basis-change
matrix determinant. -/
theorem det_toMatrix_eq_det_sq_mul_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b c : Basis ι R M) (B : BilinForm R M) :
    (B.toMatrix c).det = (b.toMatrix c).det ^ 2 * (B.toMatrix b).det := by
  simpa only [comp_id_id, LinearMap.toMatrix_id_eq_basis_toMatrix] using
    det_toMatrix_comp c b B LinearMap.id

end GramDeterminant

section GramFamily

open LinearMap (BilinForm)

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M}

end GramFamily

end LinearMap.BilinForm
