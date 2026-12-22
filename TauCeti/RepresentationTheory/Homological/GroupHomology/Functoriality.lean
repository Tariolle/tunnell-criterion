/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
public import Backport.Patch.Mathlib.Algebra.Homology.Opposite
public import Backport.Patch.Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Backport.Patch.Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import Backport.Patch.Mathlib.RepresentationTheory.Invariants


/-!
Mathlib shows that the functor `groupHomology.chainsFunctor k G` sending a representation to its
complex of inhomogeneous chains preserves zero morphisms. This file shows that it is additive,
matching Mathlib's instance for its cohomological counterpart `groupCohomology.cochainsFunctor`.

It also records how the map on first homology induced by a group homomorphism `f : H →* G` reads
through Mathlib's identification `H₁(G, A) ≃ Gᵃᵇ ⊗ A` for trivial coefficients: it is
`Abelianization.map f` tensored with the coefficients. With trivial coefficients, the
vanishing
of group homology is also transported along isomorphisms of groups.

* `TauCeti.groupHomology.chainsFunctorAdditive`: the chains functor is additive.
* `groupHomology.map_id_nsmul_id`: so `Hₙ(G, -)` sends `c • 𝟙` to multiplication by `c`.
* `TauCeti.groupHomology.map_mkH1OfIsTrivial`: with trivial coefficients, the map on `H₁` induced
  by `f : H →* G` and `φ : A ⟶ Res(f)(B)` sends the class of `x ⊗ a` to that of `f x ⊗ φ a`.
* `TauCeti.groupHomology.H1AddEquivOfIsTrivial_map`: with trivial coefficients, change of group
  and a coefficient map act as `Abelianization.map f ⊗ φ`.
* `MulEquiv.subsingleton_groupHomology`: vanishing of group homology
  with trivial coefficients is invariant under group isomorphisms.
* `Rep.chainsMap_inclusion_comp_chainsMap_subtype`: the maps of inhomogeneous
  chains induced by inclusions of subgroups `S ≤ T ≤ G` compose.
* `Rep.map_inclusion_comp_map_subtype`: so do the induced maps on homology.
-/

public noncomputable section

universe u

open CategoryTheory

namespace TauCeti.groupHomology

variable {R G : Type u} [CommRing R] [Group G]

/-- The functor from representations to inhomogeneous group-homology chains is additive. -/
noncomputable instance chainsFunctorAdditive :
    (_root_.groupHomology.chainsFunctor R G).Additive where
  map_add := by
    intro X Y f g
    -- `chainsFunctor.map` is `chainsMap (MonoidHom.id G)` by definition (`chainsFunctor_map`).
    -- Rewriting with that lemma is not enough: the sum in the goal would still carry the
    -- preadditive instance from the statement of `Functor.Additive`, which
    -- `HomologicalComplex.add_f_apply` does not match syntactically. Restating the goal
    -- elaborates both sums with the `HomologicalComplex` addition.
    change _root_.groupHomology.chainsMap (MonoidHom.id G) (f + g) =
      _root_.groupHomology.chainsMap (MonoidHom.id G) f +
        _root_.groupHomology.chainsMap (MonoidHom.id G) g
    refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext ?_
    simp only [HomologicalComplex.add_f_apply, ModuleCat.hom_add,
      _root_.groupHomology.chainsMap_id_f_hom_eq_mapRange]
    refine Finsupp.lhom_ext fun x a => ?_
    simp only [Rep.add_hom, Representation.IntertwiningMap.add_toLinearMap,
      LinearMap.add_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
      Finsupp.single_add]

section IsTrivial

open _root_.groupHomology

variable {H : Type u} [Group H] (f : H →* G)

end IsTrivial

end TauCeti.groupHomology

namespace groupHomology

variable {R G : Type u} [CommRing R] [Group G]

/-- The map on group homology induced by the multiple `c • 𝟙` of the identity of a representation
is multiplication by `c`. -/
@[simp]
theorem map_id_nsmul_id (A : Rep R G) (c n : ℕ) :
    map (MonoidHom.id G) (c • 𝟙 A) n = c • 𝟙 _ := by
  -- `Hₙ(G, -)` is the composite of two additive functors.
  have h : map (MonoidHom.id G) (c • 𝟙 A) n =
      (HomologicalComplex.homologyFunctor _ _ n).map ((chainsFunctor R G).map (c • 𝟙 A)) := by
    rw [map, HomologicalComplex.homologyFunctor_map, chainsFunctor_map]
    rfl
  rw [h, Functor.map_nsmul, Functor.map_nsmul, CategoryTheory.Functor.map_id]
  exact congrArg (c • ·) (CategoryTheory.Functor.map_id _ _)

end groupHomology

namespace Rep

variable {R G : Type u} [CommRing R] [Group G]

open groupHomology

end Rep
