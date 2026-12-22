/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Data.Matrix.Mul
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Squarefree.Basic
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations


/-!
The four blocks extracted from a matrix on sum index types are its submatrices along the
corresponding sum injections. These identities connect the block and submatrix APIs.
For a Hermitian form, the Gram matrix of two concatenated column families has the two
individual Gram matrices on the diagonal and the cross pairings off the diagonal.

The determinant of a block-diagonal matrix `Matrix.blockDiagonal' M` whose blocks may have
different index types is the product of the determinants of its blocks. This is the dependent
version of Mathlib's `Matrix.det_blockDiagonal`, and computes the determinant of a coordinatewise
endomorphism of a finite dependent product.

If every column of a square matrix `M` outside the image of an embedding `e` is the corresponding
column of the identity matrix, then `M` is block triangular for the splitting of its index type
into `Set.range e` and its complement, with identity block on the complement, so its determinant
is the determinant of the square submatrix `M.submatrix e e`.

Multiplying a matrix indexed by `n × ι` on both sides by block-diagonal matrices multiplies each
of its blocks on both sides by the corresponding diagonal blocks.

A scalar multiple of a block triangular matrix is block triangular.

On a single diagonal block `{i | b i = a}` of a ranking `b`, the square block of a product of two
block triangular matrices is the product of their square blocks, and the block diagonal matrix
with prescribed diagonal blocks on the fibres of `b` is block triangular with those blocks.
Mathlib's nonsingular inverse `M⁻¹` preserves zero entries from columns in a subset `s` to rows
outside `s`.

On a set of indices that is down-closed for a ranking `b`, the square block of a product with a
block lower triangular left factor, or a block upper triangular right factor, is the product of
the square blocks. If the leading blocks on the initial segments `{j | b j ≤ b i}` have unit
determinants, so do the leading blocks on the strict initial segments `{j | b j < b i}`.

An invertible block triangular matrix has invertible leading blocks over any commutative ring.
Consequently, multiplying on the left by an invertible block lower triangular matrix and on the
right by an invertible block upper triangular matrix preserves the condition that leading block
minors are units. This reduces the leading-minor test on a Bruhat expression `L * W * U` to the
test on its Weyl representative `W`. The middle matrix need not be invertible, the outer matrices
need not be unitriangular, and blocks may have arbitrary multiplicities. The result holds on any
down-closed set of block indices, including the empty set, before specializing to all initial
segments. In particular, it applies to weight-space blocks of arbitrary dimensions.

A matrix on a finite index type is indecomposable exactly when its transpose is, because reversing
a chain of nonzero entries of one gives a chain of nonzero entries of the other.

The rectangular identity `Matrix.rectangularIdentity m n R` is the `m × n` matrix with ones on the
diagonal `i = j` and zeros elsewhere. It is the leading `m × n` block of any square identity matrix
of size at least `m` and `n`, and its square blocks along matching row and column indices are
identity matrices.

* `Matrix.toBlocks₁₁_eq_submatrix`, `Matrix.toBlocks₁₂_eq_submatrix`,
  `Matrix.toBlocks₂₁_eq_submatrix`, and `Matrix.toBlocks₂₂_eq_submatrix`: block extraction
  as submatrix restriction.
* `Matrix.toSquareBlockProp_eq_submatrix`: a square block is the submatrix along the subtype
  inclusion.
* `Matrix.eq_fromBlocks_of_toBlocks₁₂_eq_zero_of_toBlocks₂₁_eq_zero`: a matrix with vanishing
  off-diagonal blocks is block diagonal.
* `Matrix.det_blockDiagonal'`: `(blockDiagonal' M).det = ∏ i, (M i).det`.
* `Matrix.det_eq_det_submatrix_of_col_eq_one`: the determinant of a square matrix whose columns
  off the image of an embedding `e` are those of `1` is the determinant of `M.submatrix e e`.
* `Matrix.submatrix_blockDiagonal_mul_mul_blockDiagonal`: the blocks of
  `blockDiagonal d * X * blockDiagonal d'`.
* `Matrix.BlockTriangular.smul`: `c • M` is block triangular when `M` is.
* `Matrix.BlockTriangular.toSquareBlock_mul`: on a diagonal block, the product of block
  triangular matrices is the product of their blocks.
* `Matrix.blockTriangular_reindex_blockDiagonal'` and `Matrix.toSquareBlock_reindex_blockDiagonal'`:
  the block diagonal matrix with the blocks `M a` on the fibres of `b` is block triangular with
  diagonal blocks `M a`.
* `Matrix.inv_apply_eq_zero_of_notMem_of_mem`: Mathlib's nonsingular inverse preserves a zero block
  from columns in a subset `s` to rows outside `s`.
* `Matrix.BlockTriangular.toSquareBlockProp_mul_of_toDual` and
  `Matrix.BlockTriangular.toSquareBlockProp_mul`: square blocks of products on down-closed sets.
* `Matrix.submatrix_mul_mul_of_isLowerTriangular_of_isUpperTriangular`: rectangular leading
  submatrices of `L * M * U` only involve the corresponding blocks of the factors.
* `Matrix.det_toSquareBlockProp_mul_mul`: the minor of `L * M * U` on a down-closed set is the
  product of the minors of `L`, `M` and `U`.
* `Matrix.isUnit_det_toSquareBlockProp_lt`: unit leading block minors give unit determinants of
  the leading blocks on the strict initial segments.
* `Matrix.BlockTriangular.isUnit_det_toSquareBlockProp`: leading blocks of an invertible
  block upper triangular matrix have unit determinants.
* `Matrix.BlockTriangular.isUnit_det_toSquareBlockProp_of_toDual`: the lower triangular version.
* `Matrix.isUnit_det_toSquareBlockProp_mul_mul_iff`: the unit-minor test on a down-closed set
  is unchanged by invertible triangular outer factors.
* `Matrix.forall_isUnit_det_toSquareBlockProp_le_mul_mul_iff`: preservation of the test on
  every leading block.
* `Matrix.isIndecomposable_transpose`: a matrix is indecomposable exactly when its transpose is.
* `Matrix.rectangularIdentity`: the `m × n` rectangular identity matrix.
* `Matrix.submatrix_one_castLE_eq_rectangularIdentity`: the leading `m × n` block of a square
  identity matrix is the rectangular identity.
* `Matrix.rectangularIdentity_submatrix_eq_one`: the square blocks of the rectangular identity
  along matching row and column indices are identity matrices.

* R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66 (2016),
  Chapter 5, Theorem 7.
* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, AMS (2003),
  Part II, Chapter 1.
-/

open OrderDual

namespace Matrix

-- Keep these bridges as explicit rewrite rules so block expressions retain their simp normal form.

section RectangularIdentity

variable (m n : ℕ) (R : Type*) [Zero R] [One R]

variable {m n R}

-- Not `@[simp]`, like `Matrix.one_apply`: unfolding would hide the named point in statements
-- such as `TauCeti.eval_rectangularLeadingMinorProd_rectangularIdentity`.

end RectangularIdentity

/-- The determinant of a block-diagonal matrix with blocks of possibly different sizes is the
product of the determinants of the blocks. This is the dependent version of
`Matrix.det_blockDiagonal`. -/
@[simp]
public theorem det_blockDiagonal' {o R : Type*} {m : o → Type*} [Fintype o] [DecidableEq o]
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [CommRing R] (M : ∀ i, Matrix (m i) (m i) R) :
    (blockDiagonal' M).det = ∏ i, (M i).det := by
  -- `BlockTriangular.det_fintype` needs a linear order on the block indices; any one will do.
  let _ : LinearOrder o := Equiv.linearOrder (Fintype.equivFin o)
  rw [(blockTriangular_blockDiagonal' M).det_fintype]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← det_reindex_self (Equiv.sigmaSubtype i)]
  congr 1
  ext j k
  -- The `@[simps]` lemmas of `Equiv.sigmaSubtype` only give the first component of
  -- `(Equiv.sigmaSubtype i).symm j`, so the definition is unfolded to see that it is `⟨i, j⟩`.
  simp [toSquareBlock_def, Equiv.sigmaSubtype]

/-! ### Indecomposability -/

/-! ### Diagonal blocks -/

section DiagonalBlocks

variable {m R α : Type*}

end DiagonalBlocks

/-! ### Leading blocks -/

section LeadingBlocks

variable {m R α : Type*} [Fintype m] [LinearOrder α] {b : m → α}

variable [DecidableEq m] [CommRing R] {A L M U : Matrix m m R} {p : m → Prop} [DecidablePred p]

end LeadingBlocks

end Matrix
