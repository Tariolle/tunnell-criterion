/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Regular.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Cover
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.Fintype.Card
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Squarefree.Basic
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations


/-!
Mathlib's `Matrix.BlockTriangular` API computes determinants and inverses of triangular
matrices, but not their individual diagonal entries. This file supplies the facts that
consumers keep needing: on the diagonal, a product of triangular matrices multiplies
entrywise, because `∑ k, A i k * B k i` has a single surviving term — and consequences of
that, such as the diagonal of an inverse. It also proves uniqueness of a lower-triangular Gram
factor with positive diagonal, defines upper-unitriangular matrices, and proves that strictly
upper-triangular matrices are nilpotent, as are, more generally, matrices vanishing wherever a
ranking of the indices (not necessarily injective) fails to increase strictly. A nonzero
submodule invariant under a family of strictly upper-triangular matrices contains a nonzero vector
annihilated by the whole family.

The diagonal results are stated directly for `Matrix.IsUpperTriangular` and
`Matrix.IsLowerTriangular` rather than through membership in the Borel subalgebra, since there is
no Lie theory in them. It is
`Matrix.mul_apply_diag_of_isUpperTriangular` that `TauCeti.Algebra.Lie.GeneralLinear.Borel`
consumes in that form, and all of them are available to modules with no business importing
Lie-algebra theory.

* `Matrix.BlockTriangular.det_eq_prod_diag` — a matrix that is block triangular for an injective
  ranking of its indices has the product of its diagonal entries as determinant.
* `Matrix.BlockTriangular.principalMinor_eq_prod_diag` — a principal minor of a matrix triangular
  for an injective ranking is the product of the chosen diagonal entries.
* `Matrix.mul_apply_diag_of_isUpperTriangular` — the diagonal of a product of upper-triangular
  matrices is the pointwise product of the diagonals.
* `Matrix.mul_apply_diag_of_isLowerTriangular` — the corresponding formula for lower-triangular
  matrices.
* `Matrix.IsLowerTriangular.eq_one_of_mul_transpose_self_eq_one` — a lower-triangular orthogonal
  matrix with nonnegative diagonal is the identity.
* `Matrix.IsUpperTriangular.submatrix_swap` — permuting rows and columns by an adjacent
  transposition `a ⋖ b` preserves upper triangularity when the `(a, b)` entry vanishes.
* `Matrix.IsLowerTriangular.eq_of_mul_transpose_self_eq` — lower-triangular matrices with positive
  diagonal are determined by their product with their transpose.
* `Matrix.IsLowerTriangular.submatrix_castLE_mul_transpose` — a leading principal submatrix of a
  lower-triangular Gram matrix is the Gram matrix of the corresponding submatrix.
* `Matrix.mul_apply_eq_sum_Iic_of_isLowerTriangular_of_isUpperTriangular` — an entry of a product
  of lower- and upper-triangular matrices is a sum over the columns at most both indices.
* `Matrix.IsLowerTriangular.mul_transpose_apply_eq_sum_Iic` — the Gram-matrix specialization.
* `Matrix.IsUpperTriangular.submatrix_mul` and `submatrix_pow` — restriction to order-connected
  index sets preserves multiplication and powers.
* `Matrix.pow_apply_diag_of_isUpperTriangular` — the diagonal of a power of an upper-triangular
  matrix is the corresponding power of the diagonal entry.
* `Matrix.isUpperUnitriangular_geom_sum_of_isUpperTriangular_of_diag_eq_zero` — the geometric
  series in a strictly upper-triangular matrix is upper unitriangular, for any truncation that is
  positive whenever the index type is inhabited, and
  `Matrix.isUpperUnitriangular_geom_sum_card_of_isUpperTriangular_of_diag_eq_zero` for the
  truncation at the size of the matrix.
* `Matrix.inv_apply_diag_mul_of_isUpperTriangular` — on the diagonal, the inverse inverts
  entrywise: `M⁻¹ i i * M i i = 1`.
* `Matrix.inv_apply_diag_of_isUpperTriangular` — where an upper-triangular matrix carries a `1`
  on the diagonal, so does its inverse.
* `Matrix.inv_apply_diag_mul_of_isLowerTriangular` and
  `Matrix.inv_apply_diag_of_isLowerTriangular` — the corresponding facts for lower-triangular
  matrices.
* `Matrix.IsUpperUnitriangular` — an upper-triangular matrix with diagonal one.
* `Matrix.IsUpperUnitriangular.ext` — upper-unitriangular matrices are determined by their
  entries strictly above the diagonal.
* `Matrix.IsUpperUnitriangular.submatrix` — selecting rows and columns by a strictly increasing
  map preserves upper unitriangularity.
* `Matrix.isUnit_det_of_isUpperTriangular_map` — a matrix whose image under a local ring
  homomorphism is upper triangular with unit diagonal has a unit determinant.
* `Matrix.exists_isUpperUnitriangular_mul_apply` — subtracting a combination of later rows
  from each row is left multiplication by an upper-unitriangular matrix.
* `Matrix.IsUpperUnitriangular.det_eq_one` — an upper-unitriangular matrix has determinant one.
* `Matrix.IsUpperUnitriangular.diagonal_mul_mul_diagonal` — conjugation by an invertible diagonal
  matrix preserves upper-unitriangular matrices.
* `Matrix.IsUpperUnitriangular.mul` and `Matrix.IsUpperUnitriangular.pow` — upper-unitriangular
  matrices are closed under products and natural powers.
* `Matrix.IsUpperUnitriangular.mul_single_zero_last`,
  `Matrix.IsUpperUnitriangular.single_zero_last_mul` — upper-unitriangular factors absorb the
  corner matrix unit `E₀ₙ`, and `Matrix.IsUpperUnitriangular.eq_one_add_single_zero_last` — an
  upper-unitriangular matrix vanishing away from the diagonal and the corner is `1 + t E₀ₙ`.
* `Matrix.isNilpotent_of_apply_eq_zero_of_le` — a matrix that is strictly block triangular for a
  ranking of its indices, not necessarily injective, is nilpotent.
* `Matrix.isNilpotent_of_isUpperTriangular_of_diag_eq_zero` — strict upper triangularity implies
  nilpotence.
* `Matrix.blockDiagonalPart` — the entries of a matrix between indices of equal rank for a
  ranking `b`, and `Matrix.BlockTriangular.isIdempotentElem_blockDiagonalPart`: it is idempotent
  for a block triangular idempotent.
* `Matrix.BlockTriangular.mul_apply_eq_zero_of_le` and its primed form — vanishing wherever a
  ranking of the indices does not strictly increase survives multiplication by block triangular
  matrices on either side.
* `Matrix.updateCol_mul_updateCol_apply_of_lt` — replacing the same column of both factors of a
  product with an upper-triangular right factor leaves the earlier columns of the product
  unchanged.
* `Matrix.exists_sum_mul_eq_of_isUpperUnitriangular` — a unitriangular system on a set of rows has
  a solution supported on the rows together with one further index, equal to one there.
* `TauCeti.isUpperTriangular_transvection_iff` — a transvection with its off-diagonal entry
  strictly below the diagonal is upper triangular exactly when its parameter vanishes.
* `TauCeti.vecMul_injective_of_submatrix_isUpperTriangular` — a rectangular matrix has injective
  row multiplication when a square column selection is upper triangular with nonzero diagonal.
* `TauCeti.unitDiagonalMatrixOfEntries` — the matrix with diagonal entries `1`, prescribed
  entries at the off-diagonal pairs satisfying a predicate and all other entries `0`, with its
  evaluation lemmas `TauCeti.unitDiagonalMatrixOfEntries_apply_of_mem`, `_apply_self` and
  `_apply_of_notMem`, and `TauCeti.isUpperUnitriangular_unitDiagonalMatrixOfEntries` — it is
  upper unitriangular when the pairs satisfying the predicate lie above the diagonal.
-/

public section

namespace Matrix

variable {R : Type*} {m : Type*}

section Nilpotence

variable {S : Type*} [Semiring S] {n : ℕ}

end Nilpotence

section BlockDiagonalPart

variable {S α : Type*} {b : m → α}

variable [LinearOrder α]

end BlockDiagonalPart

variable [NonUnitalNonAssocSemiring R] {n : Type*} [Fintype n] [LinearOrder n]
  {A B : Matrix n n R}

section IntervalRestriction

variable {ι κ R : Type*} [LinearOrder ι] [Fintype ι] [Fintype κ]

end IntervalRestriction

variable {S : Type*} [CommRing S] {M : Matrix n n S}

end Matrix

open scoped Matrix

namespace TauCeti

/-- **A triangular selection of coordinates makes the rows independent.** If some choice `e` of a
coordinate for each row makes the matrix upper triangular - `M i (e j) = 0` for `j < i` - with a
nonzero diagonal, then the rows are independent: the selected columns form a square submatrix whose
determinant is the product of that diagonal. -/
theorem vecMul_injective_of_submatrix_isUpperTriangular {K ι κ : Type*} [Field K]
    [Fintype ι] [LinearOrder ι] {M : Matrix ι κ K}
    (e : ι → κ) (hlt : ∀ i j, j < i → M i (e j) = 0) (hdiag : ∀ i, M i (e i) ≠ 0) :
    Function.Injective M.vecMul := by
  have hsub : Function.Injective (M.submatrix id e).vecMul := by
    refine Matrix.vecMul_injective_of_isUnit ?_
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      Matrix.det_of_isUpperTriangular (M := M.submatrix id e) fun i j hji ↦ hlt i j hji]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hdiag i
  refine fun x y hxy ↦ hsub (funext fun j ↦ ?_)
  have hcol : ∀ z : ι → K,
      (fun v ↦ v ᵥ* M.submatrix id e) z j = (fun v ↦ v ᵥ* M) z (e j) := by
    intro z
    simp [Matrix.vecMul, dotProduct]
  rw [hcol x, hcol y]
  exact congrFun hxy (e j)

/-! ### Unit-diagonal matrices with prescribed entries -/

section UnitDiagonalMatrixOfEntries

variable {ι R : Type*} [Zero R] [One R]

end UnitDiagonalMatrixOfEntries

end TauCeti

namespace Matrix

end Matrix
