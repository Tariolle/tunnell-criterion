/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.BilinearForm.Basic
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.SymplecticGroup
import TauCeti.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
import Mathlib.LinearAlgebra.Matrix.Ideal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Rank


/-!
Over a commutative ring, an orthogonal basis gives a diagonal Gram matrix and reduces divisibility
of all pairings to divisibility of its diagonal values. For a symmetric form with `2` invertible,
it also identifies the associated quadratic form with the weighted sum of squares of its
self-pairings. The hyperbolic plane can therefore have an orthogonal basis only when `2` is a
unit. Over a local ring with `2` invertible, a pairing dividing every value can be replaced by a
self-pairing with the same property. This is what gives a symmetric form with unit Gram
determinant over such a ring an orthogonal basis with unit self-pairings
(`LinearMap.BilinForm.IsSymm.exists_orthogonal_basis_isUnit_of_isUnit_det` in
`TauCeti.LinearAlgebra.BilinearForm.Odd.LocalRing`).

Over a field in which `2` is invertible, every symmetric bilinear form on a finite-dimensional
space has an orthogonal basis (`LinearMap.BilinForm.exists_orthogonal_basis`); in matrix terms,
every symmetric matrix is congruent to a diagonal one. In characteristic two this fails: a nonzero
alternating form is symmetric, and an orthogonal basis for it would make every basis pairing
vanish, hence the whole form. This file shows that the alternating forms are
the only obstruction, in every characteristic: a symmetric form has an orthogonal basis if and
only if it is zero or not alternating (`LinearMap.BilinForm.IsSymm.exists_orthogonal_basis_iff`).

For a nondegenerate form over a field in which every element is a square, for instance a finite
field of characteristic two (`isSquare_of_charTwo'`), the orthogonal basis can be rescaled: a
symmetric form that is not alternating has an **orthonormal basis**, one in which its matrix is
the identity (`LinearMap.BilinForm.IsSymm.exists_basis_toMatrix_eq_one`). Hence it is equivalent
to the standard form `Matrix.toBilin' 1`, which is itself such a form in every positive dimension
(`Matrix.isAlt_toBilin'_one_iff` in `TauCeti.LinearAlgebra.Matrix.BilinearForm`), and any two such
forms of the same dimension are equivalent. Together with the symplectic normal form of
`TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis` this gives the dichotomy for nondegenerate
forms that are alternating or symmetric: a symplectic basis when the form is alternating, an
orthonormal basis when it is not
(`LinearMap.BilinForm.Nondegenerate.exists_basis_toMatrix_eq_J_or_toMatrix_eq_one`). Over `𝔽₂`,
where every form that is alternating is symmetric, this classifies the nondegenerate symmetric
bilinear forms, which is the input to the normal forms of one-relator pro-`2` groups.

* `LinearMap.BilinForm.iIsOrtho.toMatrix_eq_diagonal`: the Gram matrix in an orthogonal basis
  is the diagonal matrix of its self-pairings.
* `LinearMap.BilinForm.iIsOrtho.equivalent_weightedSumSquares`: an orthogonal basis
  identifies the associated quadratic form with a weighted sum of squares.
* `LinearMap.BilinForm.iIsOrtho.dvd_apply`: divisibility from diagonal values.
* `LinearMap.BilinForm.isUnit_two_of_iIsOrtho_toBilin'_hyperbolic`: an orthogonal basis of the
  hyperbolic plane forces `2` to be a unit.
* `LinearMap.BilinForm.equivalent_toBilin'_diagonal_fin_two`: an orthogonal basis of a binary
  diagonal form `⟨a, c⟩` identifies it with the diagonal form of its self-pairings, in every
  characteristic.
* `LinearMap.BilinForm.IsSymm.exists_forall_apply_self_dvd_of_forall_dvd`: over a local ring with
  `2` a unit, a minimal pairing yields a minimal self-pairing.
* `LinearMap.BilinForm.IsSymm.exists_orthogonal_basis_of_isAlt_imp_eq_zero`: a symmetric form
  that is zero or not alternating has an orthogonal basis, in every characteristic.
* `LinearMap.BilinForm.IsSymm.exists_orthogonal_basis_iff`: this condition is also necessary.
* `LinearMap.BilinForm.IsSymm.exists_basis_toMatrix_eq_one`: over a field in which every element
  is a square, a nondegenerate symmetric form that is not alternating has an orthonormal basis.
* `LinearMap.BilinForm.IsSymm.equivalent_toBilin'_one`,
  `LinearMap.BilinForm.IsSymm.equivalent_of_finrank_eq`: such a form is equivalent to the standard
  form on `Fin n → K`, so any two of them of the same dimension are equivalent.
* `LinearMap.BilinForm.Nondegenerate.exists_basis_toMatrix_eq_J_or_toMatrix_eq_one`: the
  symplectic-or-orthonormal dichotomy.
* `Matrix.IsSymm.exists_isUnit_transpose_mul_mul_eq_diagonal`: when `2` is invertible in a field,
  every symmetric matrix over it is congruent to a diagonal matrix.

* A. A. Albert, *Symmetric and alternate matrices in an arbitrary field, I*, Trans. Amer. Math.
  Soc. 43 (1938), 386–436.
* O. T. O'Meara, *Introduction to Quadratic Forms*, 92:1.
* J. W. S. Cassels, *Rational Quadratic Forms*, Chapter 8.
-/

public section

namespace LinearMap.BilinForm

/-- The Gram matrix in an orthogonal basis is the diagonal matrix of the self-pairings. -/
theorem iIsOrtho.toMatrix_eq_diagonal {R M ι : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Fintype ι] [DecidableEq ι] {B : LinearMap.BilinForm R M}
    {b : Module.Basis ι R M} (hb : B.iIsOrtho b) :
    B.toMatrix b = Matrix.diagonal (fun i ↦ B (b i) (b i)) := by
  ext i j
  obtain rfl | hij := eq_or_ne i j
  · simp [toMatrix_apply]
  · simp [toMatrix_apply, iIsOrtho_def.mp hb i j hij, hij]

open LinearMap (BilinForm)
open Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M}

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : BilinForm K V}

variable [FiniteDimensional K V]

end Field

end LinearMap.BilinForm

open scoped Matrix in
/-- **A symmetric matrix over a field in which `2` is invertible is congruent to a diagonal
matrix**: `Pᵀ * A * P` is diagonal for some invertible `P`. This is the matrix form of
`LinearMap.BilinForm.exists_orthogonal_basis`. -/
theorem Matrix.IsSymm.exists_isUnit_transpose_mul_mul_eq_diagonal {K n : Type*} [Field K]
    [Invertible (2 : K)] [Fintype n] [DecidableEq n] {A : Matrix n n K} (hA : A.IsSymm) :
    ∃ (P : Matrix n n K) (d : n → K), IsUnit P ∧ Pᵀ * A * P = Matrix.diagonal d := by
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp (Matrix.isSymm_toBilin'_iff_isSymm.mpr hA))
  -- Index the orthogonal basis by `n`, so that its coordinate matrix is square.
  let w := v.reindex (v.indexEquiv (Pi.basisFun K n))
  have hw : A.toBilin'.iIsOrtho w := fun i j hij ↦ by
    simpa only [Function.onFun, w, Module.Basis.reindex_apply] using
      hv ((v.indexEquiv (Pi.basisFun K n)).symm.injective.ne hij)
  have key := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix (Pi.basisFun K n) w A.toBilin'
  rw [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin',
    hw.toMatrix_eq_diagonal] at key
  exact ⟨_, _, @isUnit_of_invertible _ _ _ ((Pi.basisFun K n).invertibleToMatrix w), key⟩
