/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Card
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Squarefree.Basic
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations


/-!
The difference of the two products of block matrices can be computed block by block.
`Matrix.fromBlocks_mul_sub_mul` records this calculation without requiring an associative
or unital coefficient ring.

The block-diagonal matrix `Matrix.fromBlocks e 0 0 f` is the direct sum of the square matrices `e`
and `f`. It is idempotent when `e` and `f` are, which is how direct sums of idempotent matrices,
and hence the addition of algebraic `K₀`, are formed. The direct sum of two matrix representations
`ρ₁ : R →ₐ[A] Matrix n₁ n₁ A` and `ρ₂ : R →ₐ[A] Matrix n₂ n₂ A` is the block-diagonal
representation `AlgHom.fromBlocks ρ₁ ρ₂`.

Idempotent matrices `e` and `f`, possibly of different sizes, are Murray–von Neumann equivalent when
`e = a * b` and `f = b * a` for rectangular matrices `a` and `b`. After normalizing `a` and `b`, the
block matrix `!![1 - e, a; b, 1 - f]` is an involution conjugating `e ⊕ 0` to `0 ⊕ f`. This is how
equivalent idempotents, such as those presenting isomorphic projective modules, become conjugate
after stabilization.

Heights `h` on `X` and `h'` on `X'` combine to the height `TauCeti.sumHeight h h'` on `X ⊕ X'`,
with `h'` shifted above every value of `h`. When the nonzero entries of square matrices `D` and
`D'` raise `h` and `h'`, those of the block upper-triangular matrix `fromBlocks D G 0 D'` raise
`sumHeight h h'`, so its paths of nonzero entries have bounded length.

The four blocks of a product `B * C` of rectangular block matrices are computed directly in terms
of the blocks of `B` and `C` via `Matrix.toBlocks₁₁_mul`, `Matrix.toBlocks₁₂_mul`,
`Matrix.toBlocks₂₁_mul`, and `Matrix.toBlocks₂₂_mul`, over any type with
`[AddCommMonoid α] [Mul α]`. When the right factor has vanishing lower-left block, the upper-left
block of the product is the product of the upper-left blocks
(`Matrix.toBlocks₁₁_mul_of_toBlocks₂₁_eq_zero`). The blocks of the identity matrix are the
identity and zero (`Matrix.toBlocks₁₁_one` and its companions), and taking a block commutes with
entrywise maps (`Matrix.toBlocks₁₁_map` and its companions).

For an upper two-block matrix, the diagonal blocks of its powers are the powers of the diagonal
blocks. Its off-diagonal block is the finite convolution of the powers of the two diagonal
blocks with the original off-diagonal block. This holds over semirings, including zeroth powers
and empty blocks.

In a block matrix `fromBlocks 0 B C 0` with zero diagonal blocks, a step of nonzero weight switches
between the two blocks of indices, so a walk whose steps all have nonzero weight alternates between
them.

* `Matrix.blockDiagonal'AlgHom`: `Matrix.blockDiagonal'` bundled as an `R`-algebra homomorphism.

* `Matrix.blockDiagonal'AlgHom_apply`: evaluation of `Matrix.blockDiagonal'AlgHom`.
* `Matrix.sum_smul_fromBlocks_zero₁₂_zero₂₁`: a block-diagonal matrix acts separately on the two
  parts of a family of vectors.
* `Matrix.toBlocks₁₁_mul`, `Matrix.toBlocks₁₂_mul`, `Matrix.toBlocks₂₁_mul`,
  `Matrix.toBlocks₂₂_mul`: the four blocks of a product of block matrices.
* `Matrix.toBlocks₁₁_add`, `Matrix.toBlocks₁₁_sub`, `Matrix.toBlocks₁₁_smul` and their analogues
  for the other three blocks: taking a block is linear.
* `Matrix.toBlocks₁₁_one`, `Matrix.toBlocks₁₁_map` and their companions: the blocks of the
  identity matrix and of an entrywise image.
* `Matrix.fromBlocks_zero₂₁_pow`: the power formula for an upper two-block matrix.
* `Matrix.isLeft_eq_iff_even_of_fromBlocks_zero₁₁_zero₂₂_ne_zero`: a walk whose steps all have
  nonzero weight in `fromBlocks 0 B C 0` is in the block of its starting point exactly at even
  times.
* `Matrix.fromBlocks₁₁NonUnitalStarAlgHom`: the corner embedding `y ↦ fromBlocks y 0 0 0` as a
  non-unital `⋆`-algebra homomorphism.
* `AlgHom.fromBlocks ρ₁ ρ₂`: the block-diagonal representation `x ↦ diag(ρ₁ x, ρ₂ x)` of two
  matrix representations, as an algebra homomorphism.
* `Matrix.conjTranspose_fromBlocks_mul_fromBlocks_mul_fromBlocks`: congruence by a
  block-diagonal matrix is blockwise congruence.
* `Matrix.diagonal_comp_sumElim`: the diagonal matrix of concatenated entries is block diagonal.
* `Matrix.fromBlocks_mul_sub_mul`: the four blocks of a difference of products.
* `IsIdempotentElem.fromBlocks_zero₁₂_zero₂₁` and `IsStarProjection.fromBlocks_zero₁₂_zero₂₁`:
  the direct sum of idempotent matrices is idempotent, and that of star projections is a star
  projection. Conversely, by `Matrix.isIdempotentElem_fromBlocks_zero₁₂_zero₂₁_iff` and
  `Matrix.isStarProjection_fromBlocks_zero₁₂_zero₂₁_iff`, so are the diagonal blocks of such a
  direct sum.
* `Matrix.fromBlocks_one_sub_mul_self_of_mul_eq` and
  `Matrix.fromBlocks_one_sub_mul_fromBlocks_mul_fromBlocks_one_sub_of_mul_eq`: Murray–von Neumann
  equivalent idempotents are conjugate after stabilization.
* `TauCeti.sumHeight_lt_of_fromBlocks`: a block upper-triangular matrix raises the height
  `TauCeti.sumHeight h h'` along its nonzero entries; `TauCeti.univ_sup_sumHeight_le` bounds
  that height.

* B. Blackadar, *K-Theory for Operator Algebras*, Chapter III, §4.
* J. Rosenberg, *Algebraic K-Theory and Its Applications*, Chapter 1.
* The alternation of walks in `fromBlocks 0 B C 0` follows the parity lemma of the closed Tau Ceti
  pull request [#45943](https://github.com/TauCetiProject/TauCeti/pull/45943).
-/

namespace Matrix

section OrthogonalSum

variable {m n p q R : Type*}

end OrthogonalSum

section ToBlocksMul

variable {n o l m p q α : Type*} [Fintype l] [Fintype m] [AddCommMonoid α] [Mul α]

/-- The upper-left block of a product of block matrices. -/
public theorem toBlocks₁₁_mul (B : Matrix (n ⊕ o) (l ⊕ m) α) (C : Matrix (l ⊕ m) (p ⊕ q) α) :
    (B * C).toBlocks₁₁ = B.toBlocks₁₁ * C.toBlocks₁₁ + B.toBlocks₁₂ * C.toBlocks₂₁ := by
  ext i j
  simp only [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, of_apply, Matrix.mul_apply, Matrix.add_apply,
    Fintype.sum_sum_type]

/-- The lower-left block of a product of block matrices. -/
public theorem toBlocks₂₁_mul (B : Matrix (n ⊕ o) (l ⊕ m) α) (C : Matrix (l ⊕ m) (p ⊕ q) α) :
    (B * C).toBlocks₂₁ = B.toBlocks₂₁ * C.toBlocks₁₁ + B.toBlocks₂₂ * C.toBlocks₂₁ := by
  ext i j
  simp only [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, of_apply, Matrix.mul_apply, Matrix.add_apply,
    Fintype.sum_sum_type]

end ToBlocksMul

section ToBlocksLinear

variable {n o l m R α : Type*}

/-- The upper-left block of a sum is the sum of the upper-left blocks. -/
@[simp]
public theorem toBlocks₁₁_add [Add α] (A B : Matrix (n ⊕ o) (l ⊕ m) α) :
    (A + B).toBlocks₁₁ = A.toBlocks₁₁ + B.toBlocks₁₁ := rfl

/-- The upper-right block of a sum is the sum of the upper-right blocks. -/
@[simp]
public theorem toBlocks₁₂_add [Add α] (A B : Matrix (n ⊕ o) (l ⊕ m) α) :
    (A + B).toBlocks₁₂ = A.toBlocks₁₂ + B.toBlocks₁₂ := rfl

/-- The lower-left block of a sum is the sum of the lower-left blocks. -/
@[simp]
public theorem toBlocks₂₁_add [Add α] (A B : Matrix (n ⊕ o) (l ⊕ m) α) :
    (A + B).toBlocks₂₁ = A.toBlocks₂₁ + B.toBlocks₂₁ := rfl

/-- The lower-right block of a sum is the sum of the lower-right blocks. -/
@[simp]
public theorem toBlocks₂₂_add [Add α] (A B : Matrix (n ⊕ o) (l ⊕ m) α) :
    (A + B).toBlocks₂₂ = A.toBlocks₂₂ + B.toBlocks₂₂ := rfl

/-- The upper-left block of a difference is the difference of the upper-left blocks. -/
@[simp]
public theorem toBlocks₁₁_sub [Sub α] (A B : Matrix (n ⊕ o) (l ⊕ m) α) :
    (A - B).toBlocks₁₁ = A.toBlocks₁₁ - B.toBlocks₁₁ := rfl

/-- The upper-right block of a difference is the difference of the upper-right blocks. -/
@[simp]
public theorem toBlocks₁₂_sub [Sub α] (A B : Matrix (n ⊕ o) (l ⊕ m) α) :
    (A - B).toBlocks₁₂ = A.toBlocks₁₂ - B.toBlocks₁₂ := rfl

/-- The lower-left block of a difference is the difference of the lower-left blocks. -/
@[simp]
public theorem toBlocks₂₁_sub [Sub α] (A B : Matrix (n ⊕ o) (l ⊕ m) α) :
    (A - B).toBlocks₂₁ = A.toBlocks₂₁ - B.toBlocks₂₁ := rfl

/-- The lower-right block of a difference is the difference of the lower-right blocks. -/
@[simp]
public theorem toBlocks₂₂_sub [Sub α] (A B : Matrix (n ⊕ o) (l ⊕ m) α) :
    (A - B).toBlocks₂₂ = A.toBlocks₂₂ - B.toBlocks₂₂ := rfl

/-- The upper-left block of a scalar multiple is the scalar multiple of the upper-left block. -/
@[simp]
public theorem toBlocks₁₁_smul [SMul R α] (r : R) (A : Matrix (n ⊕ o) (l ⊕ m) α) :
    (r • A).toBlocks₁₁ = r • A.toBlocks₁₁ := rfl

/-- The upper-right block of a scalar multiple is the scalar multiple of the upper-right block. -/
@[simp]
public theorem toBlocks₁₂_smul [SMul R α] (r : R) (A : Matrix (n ⊕ o) (l ⊕ m) α) :
    (r • A).toBlocks₁₂ = r • A.toBlocks₁₂ := rfl

/-- The lower-left block of a scalar multiple is the scalar multiple of the lower-left block. -/
@[simp]
public theorem toBlocks₂₁_smul [SMul R α] (r : R) (A : Matrix (n ⊕ o) (l ⊕ m) α) :
    (r • A).toBlocks₂₁ = r • A.toBlocks₂₁ := rfl

/-- The lower-right block of a scalar multiple is the scalar multiple of the lower-right block. -/
@[simp]
public theorem toBlocks₂₂_smul [SMul R α] (r : R) (A : Matrix (n ⊕ o) (l ⊕ m) α) :
    (r • A).toBlocks₂₂ = r • A.toBlocks₂₂ := rfl

end ToBlocksLinear

section ToBlocksOne

variable {n m α : Type*} [DecidableEq n] [DecidableEq m] [Zero α] [One α]

end ToBlocksOne

section ToBlocksMap

variable {n o l m α β : Type*} (M : Matrix (n ⊕ o) (l ⊕ m) α) (f : α → β)

end ToBlocksMap

end Matrix

namespace AlgHom

variable {A : Type*} [CommSemiring A] {R : Type*} [Semiring R] [Algebra A R]
  {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]

end AlgHom

section MurrayVonNeumann

variable {m n α : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Ring α]
  {e : Matrix m m α} {f : Matrix n n α} {a : Matrix m n α} {b : Matrix n m α}

end MurrayVonNeumann

namespace TauCeti

section SumHeight

open Finset

variable {X X' A : Type*}

end SumHeight

end TauCeti
