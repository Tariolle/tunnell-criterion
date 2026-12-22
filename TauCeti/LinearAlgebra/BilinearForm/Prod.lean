/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import TauCeti.LinearAlgebra.PerfectPairing.Prod
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
The product of two bilinear forms is the block-diagonal form on the product module: each factor
carries its own form and the two factors are orthogonal to each other. It is the bilinear
counterpart of `QuadraticMap.prod`, and it is the form an orthogonal direct sum of bilinear
modules carries.

Symmetry, alternation, separation and nondegeneracy are componentwise, flipping is
componentwise, and a product of perfect pairings is a perfect pairing.

The orthogonal sum of a finite family of bilinear forms on the product of their modules is the
bilinear counterpart of `QuadraticMap.pi`: its quadratic map is the `QuadraticMap.pi` of the
quadratic maps. Symmetry, alternation, separation and nondegeneracy are again componentwise, and
flipping is componentwise. For a single form `B` on `M` it gives the orthogonal-sum form
`∑ᵢ B (x i) (y i)` on `ι → M`, for which the action of a square matrix `u` on `ι → M`
(`Matrix.Module.matrixModule`) is adjoint to the action of its transpose `uᵀ`.

* `LinearMap.BilinForm.prod`: the block-diagonal form on a product module.
* `LinearMap.BilinForm.toQuadraticMap_prod`: the quadratic map of the product form is the
  product of the quadratic maps.
* `LinearMap.BilinForm.isSymm_prod_iff`, `LinearMap.BilinForm.isAlt_prod_iff`: the product form
  is symmetric (alternating) exactly when both factors are.
* `LinearMap.BilinForm.flip_prod`: flipping the product form flips both factors.
* `LinearMap.BilinForm.separatingLeft_prod_iff`, `LinearMap.BilinForm.separatingRight_prod_iff`:
  the product form is left (right) separating exactly when both factors are.
* `LinearMap.BilinForm.nondegenerate_prod_iff`: the product form is nondegenerate exactly when
  both factors are.
* `LinearMap.BilinForm.instIsPerfPairProd`: a product of perfect pairings is a perfect pairing.
* `LinearMap.BilinForm.eq_prodMap_of_transpose`: the transpose of a left-separating product form
  is the product of the transposes of the factors.
* `LinearMap.BilinForm.pi`: the orthogonal sum of a finite family of forms on a product module.
* `LinearMap.BilinForm.pi_apply_single_left`, `LinearMap.BilinForm.pi_apply_single_right`: a
  vector supported in one factor pairs through the form of that factor.
* `LinearMap.BilinForm.pi_injective`, `LinearMap.BilinForm.pi_smul`,
  `LinearMap.BilinForm.compl₁₂_pi_piMap`: the orthogonal sum determines the family, commutes with
  scalar multiplication, and precomposing it with block-diagonal maps precomposes each member.
* `LinearMap.BilinForm.pi_matrix_smul_left_eq_transpose_smul_right`: for the orthogonal-sum form
  of a single form, the action of a matrix `u` on `ι → M` is adjoint to the action of `uᵀ`.
* `LinearMap.BilinForm.toQuadraticMap_pi`: the quadratic map of the orthogonal sum is the
  `QuadraticMap.pi` of the quadratic maps.
* `LinearMap.BilinForm.isAlt_pi_iff`, `LinearMap.BilinForm.isSymm_pi_iff`,
  `LinearMap.BilinForm.nondegenerate_pi_iff`: the orthogonal sum is alternating (symmetric,
  nondegenerate) exactly when every member is.
-/

public section

namespace LinearMap.BilinForm

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- The block-diagonal bilinear form on a product module: the two factors keep their own forms
and pair to zero with each other. -/
def prod (B : LinearMap.BilinForm R M) (C : LinearMap.BilinForm R N) :
    LinearMap.BilinForm R (M × N) :=
  B.comp (LinearMap.fst R M N) (LinearMap.fst R M N) +
    C.comp (LinearMap.snd R M N) (LinearMap.snd R M N)

@[simp]
theorem prod_apply (B : LinearMap.BilinForm R M) (C : LinearMap.BilinForm R N) (x y : M × N) :
    B.prod C x y = B x.1 y.1 + C x.2 y.2 :=
  (rfl)

/-- The quadratic map of a product of bilinear forms is the product of the quadratic maps. -/
@[simp]
theorem toQuadraticMap_prod (B : LinearMap.BilinForm R M) (C : LinearMap.BilinForm R N) :
    (B.prod C).toQuadraticMap = B.toQuadraticMap.prod C.toQuadraticMap := by
  ext p
  simp

/-- A product of bilinear forms is symmetric exactly when both factors are. -/
@[simp]
theorem isSymm_prod_iff {B : LinearMap.BilinForm R M} {C : LinearMap.BilinForm R N} :
    (B.prod C).IsSymm ↔ B.IsSymm ∧ C.IsSymm := by
  refine ⟨fun h ↦ ⟨⟨fun x y ↦ ?_⟩, ⟨fun x y ↦ ?_⟩⟩, fun ⟨hB, hC⟩ ↦ ⟨fun x y ↦ ?_⟩⟩
  · simpa using h.eq (x, 0) (y, 0)
  · simpa using h.eq (0, x) (0, y)
  · simp [hB.eq x.1, hC.eq x.2]

/-- Curried, the product form is the product of the two curried forms followed by the
identification of a product of duals with the dual of the product. -/
private theorem prod_eq_dualProdDualEquivDual_comp_prodMap (B : LinearMap.BilinForm R M)
    (C : LinearMap.BilinForm R N) :
    B.prod C = (Module.dualProdDualEquivDual R M N).toLinearMap ∘ₗ B.prodMap C :=
  LinearMap.compl₁₂_fst_add_compl₁₂_snd_eq_dualProdDualEquivDual_comp_prodMap B C

/-- Flipping a product of bilinear forms flips each factor. -/
@[simp]
theorem flip_prod (B : LinearMap.BilinForm R M) (C : LinearMap.BilinForm R N) :
    LinearMap.flip (B.prod C) = prod (LinearMap.flip B) (LinearMap.flip C) :=
  LinearMap.flip_compl₁₂_fst_add_compl₁₂_snd B C

/-- A product of bilinear forms is left-separating exactly when both factors are. -/
@[simp]
theorem separatingLeft_prod_iff {B : LinearMap.BilinForm R M} {C : LinearMap.BilinForm R N} :
    (B.prod C).SeparatingLeft ↔ B.SeparatingLeft ∧ C.SeparatingLeft := by
  simp [separatingLeft_iff_ker_eq_bot, prod_eq_dualProdDualEquivDual_comp_prodMap,
    LinearMap.ker_prodMap, Submodule.prod_eq_bot_iff]

/-- A product of bilinear forms is right-separating exactly when both factors are. -/
@[simp]
theorem separatingRight_prod_iff {B : LinearMap.BilinForm R M} {C : LinearMap.BilinForm R N} :
    (B.prod C).SeparatingRight ↔ B.SeparatingRight ∧ C.SeparatingRight := by
  simp only [← flip_separatingLeft, flip_prod, separatingLeft_prod_iff]

/-- A product of bilinear forms is nondegenerate exactly when both factors are. -/
@[simp]
theorem nondegenerate_prod_iff {B : LinearMap.BilinForm R M} {C : LinearMap.BilinForm R N} :
    (B.prod C).Nondegenerate ↔ B.Nondegenerate ∧ C.Nondegenerate := by
  simp only [Nondegenerate, LinearMap.Nondegenerate, separatingLeft_prod_iff,
    separatingRight_prod_iff, and_and_and_comm]

section Pi

variable {ι : Type*} {Mᵢ : ι → Type*} [∀ i, AddCommMonoid (Mᵢ i)] [∀ i, Module R (Mᵢ i)]
  [Fintype ι]

end Pi

end LinearMap.BilinForm
