/-
Copyright (c) 2021 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin, Eric Wieser

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Nat.Totient
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.RingTheory.SimpleModule.Basic
public import Backport.Patch.Mathlib.Algebra.Algebra.Hom
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.Algebra.Order.Hom.MonoidWithZero
public import Backport.Patch.Mathlib.Algebra.Polynomial.Basic
public import Backport.Patch.Mathlib.Algebra.Polynomial.Coeff
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.Operations
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Algebra.Ring.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Defs
public import Backport.Patch.Mathlib.Algebra.Squarefree.Basic
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.Constructions
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.LinearAlgebra.Prod
public import Backport.Patch.Mathlib.LinearAlgebra.TensorProduct.Tower
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic

/- Declarations of `Mathlib.LinearAlgebra.Matrix.Rank` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Rank of matrices

The rank of a matrix `A` is defined to be the rank of range of the linear map corresponding to `A`.
This definition does not depend on the choice of basis, see `Matrix.rank_eq_finrank_range_toLin`.

## Main declarations

* `Matrix.rank`: the rank of a matrix
* `Matrix.cRank`: the rank of a matrix as a cardinal
* `Matrix.eRank`: the rank of a matrix as a term in `ℕ∞`.

## Main results

* `Matrix.rank_eq_finrank_range_toLin`: the rank equals the dimension of the range of the
corresponding linear map, and is therefore independent of the choice of bases.
* `Matrix.rank_eq_finrank_span_cols`, `Matrix.rank_eq_finrank_span_row`: the rank equals the
dimension of the space spanned by the columns (resp. rows).
* `Matrix.rank_transpose`: transposing a matrix does not change its rank.
* `Matrix.rank_mul_le`: the rank of `A * B` is at most the rank of `A` and at most the rank of `B`.
* `Matrix.rank_mul_eq_left_of_isUnit_det`, `Matrix.rank_mul_eq_right_of_isUnit_det`: multiplying by
an invertible matrix does not change the rank.
* `Matrix.exists_rank_normal_form`: every square matrix over a field can be brought, by left and
right multiplication by invertible matrices, into the block form `fromBlocks 1 0 0 0`, where the
identity block has size equal to the rank of the matrix.
-/

@[expose] public section

open Matrix

namespace Matrix

open Module Cardinal Set Submodule

universe ul um um₀ un un₀ uo uR
variable {l : Type ul} {m : Type um} {m₀ : Type um₀} {n : Type un} {n₀ : Type un₀} {o : Type uo}
variable {R : Type uR}

section Infinite

variable [Semiring R]

@[simp] theorem toENat_cRank (A : Matrix m n R) : A.cRank.toENat = A.eRank := rfl

end Infinite

section Field

variable [Field R]

end Field

/-! ### Lemmas about transpose and conjugate transpose

This section contains lemmas about the rank of `Matrix.transpose` and `Matrix.conjTranspose`.

Unfortunately the proofs are essentially duplicated between the two; `ℚ` is a linearly-ordered ring
but can't be a star-ordered ring, while `ℂ` is star-ordered (with `open ComplexOrder`) but
not linearly ordered. For now we don't prove the transpose case for `ℂ`.

TODO: the lemmas `Matrix.rank_transpose` and `Matrix.rank_conjTranspose` current follow a short
proof that is a simple consequence of `Matrix.rank_transpose_mul_self` and
`Matrix.rank_conjTranspose_mul_self`. This proof pulls in unnecessary assumptions on `R`, and should
be replaced with a proof that uses Gaussian reduction or argues via linear combinations.
-/

section StarOrderedField

variable [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

-- this follows the proof here https://math.stackexchange.com/a/81903/1896

end StarOrderedField

section LinearOrderedField

variable [Fintype m] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

end LinearOrderedField

end Matrix

-- TODO: generalize to `cRank` then deprecate
