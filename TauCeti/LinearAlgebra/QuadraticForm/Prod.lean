/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
The orthogonal product `(Q₁, Q₂) ↦ Q₁.prod Q₂` is linear in the pair of quadratic maps
(`QuadraticMap.prodLinear`).

Mathlib records the commutativity isometries of `QuadraticMap.prod`
(`QuadraticMap.IsometryEquiv.prodComm` and `QuadraticMap.IsometryEquiv.prodProdProdComm`). This
file adds the two remaining structural ones: the associator, and the deletion of a factor whose
module is trivial. Together with `QuadraticMap.IsometryEquiv.prodComm` they are what makes
orthogonal sum a commutative monoid operation on isometry classes of quadratic forms; the
left-commutativity isometry `Q₁ ⊕ (Q₂ ⊕ Q₃) ≅ Q₂ ⊕ (Q₁ ⊕ Q₃)` is recorded as a composite of them.
For an orthogonal sum `QuadraticMap.pi` indexed by `Fin (n + 1)`, splitting off the first summand
is likewise isometric, which lets such a sum be assembled one summand at a time; reindexing an
orthogonal sum along an equivalence of its index types is isometric; and so is deleting the
summands of an orthogonal sum that are carried by trivial modules.

For a quadratic form over a commutative ring, it also records the isometry associated to a
direct-sum decomposition of the underlying module that is orthogonal for the polar form.

Finally, it embeds the product of the orthogonal groups of two quadratic maps with a common
codomain into the orthogonal group of their orthogonal sum, acting componentwise, and identifies
the image: an orthogonal transformation of `Q₁.prod Q₂` is such an orthogonal sum exactly when it
maps each summand into itself. No finiteness is needed for this, since a linear automorphism of
`M₁ × M₂` preserving both summands is automatically a product of automorphisms of the summands.
For finite free modules the determinant of an orthogonal sum is the product of the determinants,
so the embedding restricts to the special orthogonal groups. Concatenating orthogonal families of
the two summands gives an orthogonal family of the orthogonal sum.

* `QuadraticMap.prodLinear`: the orthogonal product `(Q₁, Q₂) ↦ Q₁.prod Q₂`, as a linear map.
* `QuadraticMap.Isometry.prodMap`: the product `f₁.prodMap f₂` of two quadratic isometries.
* `QuadraticMap.IsometryEquiv.prodAssoc`: `LinearEquiv.prodAssoc` is isometric.
* `QuadraticMap.IsometryEquiv.prodLeftComm`: exchanging the first two factors of
  `Q₁ ⊕ (Q₂ ⊕ Q₃)` is isometric.
* `QuadraticMap.IsometryEquiv.uniqueProd` and `QuadraticMap.IsometryEquiv.prodUnique`:
  `LinearEquiv.uniqueProd` and `LinearEquiv.prodUnique` are isometric.
* `QuadraticMap.IsometryEquiv.consPi`: `Fin.consLinearEquiv` is isometric.
* `QuadraticMap.IsometryEquiv.piCongrLeft`: `LinearEquiv.piCongrLeft` is isometric.
* `QuadraticMap.IsometryEquiv.piCongr`, `QuadraticMap.IsometryEquiv.piCongr'`: transporting an
  orthogonal sum along an equivalence of index types and summandwise isometries.
* `QuadraticMap.IsometryEquiv.piSubtype`: deleting the summands of an orthogonal sum that are
  carried by trivial modules is isometric.
* `QuadraticMap.IsometryEquiv.prodRestrictOfIsCompl`: a direct sum of two polar-orthogonal
  complementary subspaces is isometric to the original form.
* `QuadraticMap.IsometryEquiv.prodRestrictOrthogonal`: the special case of a subspace and its
  polar orthogonal complement.
* `QuadraticMap.orthogonalGroupProd`: the orthogonal sum `O(Q₁) × O(Q₂) →* O(Q₁.prod Q₂)`.
* `QuadraticMap.specialOrthogonalGroupProd`: its restriction
  `SO(Q₁) × SO(Q₂) →* SO(Q₁.prod Q₂)`.

* `QuadraticMap.orthogonalGroupProd_injective` and
  `QuadraticMap.specialOrthogonalGroupProd_injective`: both maps are injective.
* `QuadraticMap.mem_range_orthogonalGroupProd_iff`: the image of `orthogonalGroupProd` is exactly
  the subgroup of orthogonal transformations of `Q₁.prod Q₂` preserving both summands.
* `QuadraticMap.mem_range_specialOrthogonalGroupProd_iff`: the image of
  `specialOrthogonalGroupProd` consists of the special orthogonal transformations preserving both
  summands whose two diagonal blocks have determinant one.
* `QuadraticMap.det_orthogonalGroupProd`: the determinant of an orthogonal sum is the product of
  the determinants.
* Naturality, left- and right-unit, associativity, and symmetry coherences of
  `orthogonalGroupProd` and `specialOrthogonalGroupProd` under `IsometryEquiv.prod`,
  `IsometryEquiv.uniqueProd`, `IsometryEquiv.prodUnique`, `IsometryEquiv.prodAssoc`, and
  `IsometryEquiv.prodComm`.
* `QuadraticMap.equivalent_pi_succ_prod`, `QuadraticMap.equivalent_pi_zero_prod`: splitting off
  the first summand of an orthogonal sum indexed by `Fin (n + 1)`, and deleting an empty one, next
  to a further orthogonal summand.
* `QuadraticMap.isOrthoᵢ_associated_prod`: orthogonal families of the summands concatenate to an
  orthogonal family of `Q₁.prod Q₂`.
* `QuadraticMap.polar_pi_single_left`, `QuadraticMap.polar_pi_single_right`,
  `QuadraticMap.nondegenerate_polarBilin_prod_iff`,
  `QuadraticMap.nondegenerate_polarBilin_pi_iff`: single-summand polarization and nondegeneracy of
  the polar form of an orthogonal product or finite orthogonal sum.

* O. T. O'Meara, *Introduction to Quadratic Forms* (1963), §43.
-/

public section

namespace QuadraticMap

section Smul

variable {R S M₁ M₂ P : Type*} [CommSemiring R] [Monoid S]
  [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid P]
  [Module R M₁] [Module R M₂] [Module R P]
  [DistribMulAction S P] [SMulCommClass S R P]

end Smul

section Linear

variable (R M₁ M₂ P : Type*) [CommSemiring R] [AddCommMonoid M₁] [AddCommMonoid M₂]
  [AddCommMonoid P] [Module R M₁] [Module R M₂] [Module R P]

variable {R M₁ M₂ P}

section SumElim

variable {ι κ : Type*} {Q₁ : ι → QuadraticMap R M₁ P} {Q₂ : κ → QuadraticMap R M₂ P}

end SumElim

end Linear

variable {R M₁ M₂ M₃ P : Type*} [CommSemiring R] [AddCommMonoid M₁] [AddCommMonoid M₂]
  [AddCommMonoid M₃] [AddCommMonoid P] [Module R M₁] [Module R M₂] [Module R M₃] [Module R P]

/-- `LinearEquiv.prodAssoc` is isometric. -/
def IsometryEquiv.prodAssoc (Q₁ : QuadraticMap R M₁ P) (Q₂ : QuadraticMap R M₂ P)
    (Q₃ : QuadraticMap R M₃ P) :
    ((Q₁.prod Q₂).prod Q₃).IsometryEquiv (Q₁.prod (Q₂.prod Q₃)) where
  toLinearEquiv := LinearEquiv.prodAssoc R M₁ M₂ M₃
  map_app' _ := by simp [add_assoc]

/-- `LinearEquiv.uniqueProd` is isometric: a factor carried by a trivial module may be deleted
from an orthogonal product. -/
def IsometryEquiv.uniqueProd [Unique M₁] (Q₁ : QuadraticMap R M₁ P) (Q₂ : QuadraticMap R M₂ P) :
    (Q₁.prod Q₂).IsometryEquiv Q₂ where
  toLinearEquiv := LinearEquiv.uniqueProd
  map_app' m := by simp [Subsingleton.elim m.1 0]

section prodProdProdComm

variable {N₁ N₂ : Type*} [AddCommMonoid N₁] [AddCommMonoid N₂] [Module R N₁] [Module R N₂]
  (Q₁ : QuadraticMap R M₁ P) (Q₂ : QuadraticMap R M₂ P) (Q₃ : QuadraticMap R N₁ P)
  (Q₄ : QuadraticMap R N₂ P)

end prodProdProdComm

section PiCongr

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {M : ι → Type*} {N : κ → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [∀ k, AddCommMonoid (N k)] [∀ k, Module R (N k)]
  {Q₁ : ∀ i, QuadraticMap R (M i) P} {Q₂ : ∀ k, QuadraticMap R (N k) P}

end PiCongr

section OrthogonalDecomposition

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A decomposition of a quadratic space into two complementary subspaces that are orthogonal for
the polar form gives an isometry from the product of the two restricted forms to the original
form. -/
noncomputable def IsometryEquiv.prodRestrictOfIsCompl (Q : QuadraticForm R V)
    {W W' : Submodule R V} (hWW' : IsCompl W W') (horth : ∀ a ∈ W, ∀ c ∈ W', polar Q a c = 0) :
    ((Q.restrict W).prod (Q.restrict W')).IsometryEquiv Q where
  toLinearEquiv := W.prodEquivOfIsCompl W' hWW'
  map_app' x := by
    -- Expose the complementary-subspace equivalence as addition of the two components.
    change Q ((x.1 : V) + x.2) = Q x.1 + Q x.2
    rw [QuadraticMap.map_add Q, horth _ x.1.property _ x.2.property, add_zero]

/-- An orthogonal direct-sum decomposition of a quadratic space, orthogonal for the polar form,
gives an isometry from the product of the two restricted forms to the original form. -/
noncomputable def IsometryEquiv.prodRestrictOrthogonal (Q : QuadraticForm R V)
    (W : Submodule R V) (hW : IsCompl W (LinearMap.BilinForm.orthogonal Q.polarBilin W)) :
    ((Q.restrict W).prod
      (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin W))).IsometryEquiv Q :=
  IsometryEquiv.prodRestrictOfIsCompl Q hW fun a ha _ hc ↦
    (isOrtho_polarBilin.mp (hc a ha)).polar_eq_zero

end OrthogonalDecomposition

end QuadraticMap

open QuadraticMap

namespace QuadraticMap

open TauCeti.QuadraticMap

section OrthogonalGroup

variable {R M₁ M₂ N : Type*} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid N] [Module R N]
  (Q₁ : QuadraticMap R M₁ N) (Q₂ : QuadraticMap R M₂ N)

end OrthogonalGroup

section SpecialOrthogonalGroup

variable {R M₁ M₂ N : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommMonoid N] [Module R N]
  (Q₁ : QuadraticMap R M₁ N) (Q₂ : QuadraticMap R M₂ N)
  [Module.Free R M₁] [Module.Finite R M₁] [Module.Free R M₂] [Module.Finite R M₂]

end SpecialOrthogonalGroup

section Reflection

variable {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] (Q₁ : QuadraticForm R M₁) (Q₂ : QuadraticForm R M₂)

end Reflection

section Orthogonal

variable {R M₁ M₂ N : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N] [Module R N]
  {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}

end Orthogonal

section PolarNondegenerate

variable {R M₁ M₂ P : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup P] [Module R P]

end PolarNondegenerate

end QuadraticMap
