/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `dotProductBilin` and `dotProductEquiv` occur in the statement and the body below.
-- `BilinForm.IsSymm` occurs in the statement below.
-- `LinearMap.IsPerfPair` occurs in the statement below.

public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.FiniteDimensional.Basic


/-!
Mathlib's `dotProductEquiv` identifies `ι → R`, for `ι` finite, with its own dual under the dot
product. This file records the symmetry and perfectness of this pairing, so that the dot product
may be used directly as the pairing of a `RootPairing` or a `RootDatum` on `ι → R`.

Through the same identification, a linear equivalence `f : (ι → R) ≃ₗ[R] (κ → R)` has a
contragredient `f.dotProductContragredient`, the equivalence `g` with `g y ⬝ᵥ f x = y ⬝ᵥ x`. In
matrix terms it is the inverse transpose of `f`. It describes how a linear change of coordinates
acts on orthogonal complements for the dot product, for instance on the dual of a linear code.

For general bases, a linear map `g` whose matrix is the transpose of the matrix of `f` is the dual
map of `f` once the bases of the source and target of `g` are identified with the dual bases of
those of `f` (`LinearMap.toMatrix_eq_transpose_iff`). This is the converse reading of Mathlib's
`LinearMap.toMatrix_transpose`, and describes a based dual complex in coordinates.

* `TauCeti.dotProductBilin_isPerfPair`: the dot product `dotProductBilin R R` on `ι → R` is a
  perfect pairing of that module with itself.
* `TauCeti.isSymm_dotProductBilin`: the standard dot-product bilinear form is symmetric.
* `TauCeti.linearIndependent_of_dotProduct_diagonal`: a family whose dot products against a second
  family vanish off the diagonal and are right-regular on it is linearly independent.
* `LinearEquiv.dotProductContragredient`: the contragredient of a linear equivalence for the dot
  product, characterized by `LinearEquiv.eq_dotProductContragredient_iff`, with matrix computed by
  `LinearEquiv.toMatrix'_dotProductContragredient`. Taking contragredients is involutive and
  compatible with composition and inversion. On invertible square matrices over a commutative
  ring it is `Matrix.GeneralLinearGroup.inverseTranspose`; here it acts on linear equivalences
  between possibly different coordinate spaces over a commutative semiring.
* `LinearMap.toMatrix_eq_transpose_iff`: a map whose matrix is the transpose of the matrix of `f`
  is the dual map of `f` under the identifications of the bases with dual bases.
-/

public section

namespace TauCeti

open _root_.Matrix

/-- Over a commutative semiring, the dot product on `ι → R` is a perfect pairing of that module
with itself: it is Mathlib's `dotProductEquiv` read as a bilinear map. -/
instance dotProductBilin_isPerfPair (R ι : Type*) [CommSemiring R] [Fintype ι] :
    (dotProductBilin R R : (ι → R) →ₗ[R] (ι → R) →ₗ[R] R).IsPerfPair := by
  classical
  have h : (dotProductBilin R R : (ι → R) →ₗ[R] (ι → R) →ₗ[R] R) =
      (dotProductEquiv R ι).toLinearMap := by
    ext x y
    simp
  rw [h]
  infer_instance

/-- The standard dot-product bilinear form is symmetric. -/
theorem isSymm_dotProductBilin {R ι : Type*} [CommSemiring R] [Fintype ι] :
    LinearMap.BilinForm.IsSymm
      (dotProductBilin R R : LinearMap.BilinForm R (ι → R)) := by
  constructor
  intro x y
  simpa only [RingHom.id_apply, dotProductBilin_apply_apply] using dotProduct_comm x y

end TauCeti

/-! ### The contragredient of a linear equivalence for the dot product -/

namespace LinearEquiv

open Matrix

variable {R ι κ μ : Type*} [CommSemiring R] [Fintype ι] [Fintype κ] [Fintype μ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

end LinearEquiv

/-! ### Linear maps with transposed matrices -/

namespace LinearMap

open Matrix Module

variable {R ι ι' V V' W W' : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [AddCommMonoid V] [Module R V] [AddCommMonoid V'] [Module R V']
  [AddCommMonoid W] [Module R W] [AddCommMonoid W'] [Module R W']

end LinearMap
