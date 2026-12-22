/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.RepresentationTheory.Continuous.TopRep
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Action.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.RepresentationTheory.Continuous.Basic


/-!
This file proves that the compatible-pair map on continuous cohomology is additive in its
coefficient morphism. Over a commutative coefficient ring it also commutes with scalar
multiplication. Consequently `Hⁿ(G, -)`, packaged as
`TauCeti.ContinuousCohomology.continuousCohomologyFunctor`, is an additive and linear functor.

The proof follows the construction through Mathlib's coinduced resolution: `resolutionMap`,
`cochainsMap`, `cocyclesMap`, and finally the induced map on homology. The cochain- and
cocycle-level statements are public because later constructions, in particular connecting maps
and cup products, need linearity before passing to cohomology.

* `TauCeti.ContinuousCohomology.map_add` and `TauCeti.ContinuousCohomology.map_smul` give
  additivity and linearity of the map associated to a compatible pair.
* `TauCeti.ContinuousCohomology.mapAddHom` and
  `TauCeti.ContinuousCohomology.mapLinearMap` bundle that dependence as an additive homomorphism
  and a linear map.
* `TauCeti.ContinuousCohomology.continuousCochainsFunctor` is the functor of homogeneous cochain
  complexes, with `continuousCochainsFunctorCompHomologyIso`; its action on maps of discrete
  modules is `cochainsMap_ofDiscreteModulePair_id`. It is additive
  (`continuousCochainsFunctor_additive`) and, over a commutative coefficient ring, linear
  (`continuousCochainsFunctor_linear`).
* `TauCeti.ContinuousCohomology.continuousCohomologyFunctor_additive` and
  `TauCeti.ContinuousCohomology.continuousCohomologyFunctor_linear` install the corresponding
  functor instances.
* `TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_of_subsingleton`: continuous
  cohomology vanishes on subsingleton coefficients, a consequence of additivity.
* `TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_ofDiscreteModule_of_subsingleton`:
  the same for the discrete module attached to a subsingleton carrier.
* `TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_of_iso`: continuous cohomology
  vanishes on coefficients isomorphic to ones on which it vanishes.
* `TauCeti.ContinuousCohomology.map_ofDiscreteModulePair_bijective_of_continuousMulEquiv`: the map
  along a topological group isomorphism and an equivariant isomorphism of discrete modules is
  bijective.
* `subsingleton_continuousCohomology_ofDiscreteModule_of_continuousMulEquiv`: consequently,
  vanishing transfers along such a pair.
-/

public section

open CategoryTheory

namespace TauCeti.ContinuousCohomology

open _root_.ContinuousCohomology _root_.TopRep _root_.ContRepresentation

universe u v w

variable {R : Type u} {G H : Type v} [Ring R] [TopologicalSpace R]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep R G} {Y : TopRep R H}

@[simp]
private theorem resolutionMap_add (φ : H →ₜ* G) (f g : TopRep.res φ X ⟶ Y) (i : ℕ) :
    resolutionMap φ (f + g) i = resolutionMap φ f i + resolutionMap φ g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [resolutionMap_succ, resolutionMap_succ, resolutionMap_succ, ih]
    ext F x
    rfl

/-- Compatible-pair cochain maps are additive in the coefficient morphism. -/
@[simp]
theorem cochainsMap_add (φ : H →ₜ* G) (f g : TopRep.res φ X ⟶ Y) :
    cochainsMap φ (f + g) = cochainsMap φ f + cochainsMap φ g := by
  ext i v
  simp only [cochainsMap_f, resolutionMap_add]
  rfl

section Linear

variable {R : Type u} [CommRing R] [TopologicalSpace R]
  {X : TopRep R G} {Y : TopRep R H}

end Linear

section Additive

variable (R : Type u) [Ring R] [TopologicalSpace R]
  (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {R G} in
/-- Continuous cohomology vanishes on a coefficient representation isomorphic to one on which it
vanishes: the coefficient map of the isomorphism is a bijection of the cohomology modules. -/
theorem subsingleton_continuousCohomology_of_iso {X Y : TopRep R G} (e : X ≅ Y) (n : ℕ)
    [Subsingleton (continuousCohomology n Y)] : Subsingleton (continuousCohomology n X) :=
  haveI : IsIso (coeffMap e.hom n) := (continuousCohomologyFunctor R G n).map_isIso e.hom
  (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso (coeffMap e.hom n))).subsingleton

end Additive

section Linear

variable (R : Type u) [CommRing R] [TopologicalSpace R]
  (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

end Linear

/-! ### The cochain functor -/

section Functor

variable (R : Type u) [Ring R] [TopologicalSpace R]
  (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

-- Exposed because the generated `@[simps]` field lemmas are `rfl` proofs about this body.
/-- Mathlib's homogeneous cochain complex `TopRep.homogeneousCochains` as a functor in the
coefficients. Its action on morphisms is the compatible-pair cochain map at `φ = id`, the
cochain-level counterpart of `TauCeti.ContinuousCohomology.coeffMap`. -/
@[expose, simps]
noncomputable def continuousCochainsFunctor :
    TopRep.{v} R G ⥤ CochainComplex (TopModuleCat.{v} R) ℕ where
  obj X := TopRep.homogeneousCochains X
  map f := cochainsMap (ContinuousMonoidHom.id G) f
  map_id X := cochainsMap_id X
  map_comp f g := cochainsMap_comp (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G) f g

/-- The cochain functor is additive in the coefficient representation. -/
noncomputable instance continuousCochainsFunctor_additive :
    (continuousCochainsFunctor R G).Additive where
  map_add {_X _Y} {f g} := cochainsMap_add (ContinuousMonoidHom.id G) f g

end Functor

section FunctorLinear

variable (R : Type u) [CommRing R] [TopologicalSpace R]
  (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

end FunctorLinear

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- After forgetting topologies, the map `Hⁿ(G, X) ⟶ Hⁿ(H, Y)` of a compatible pair is the map
induced on the homology of the forgotten homogeneous-cochain complexes by `cochainsMap φ f`,
conjugated by the identifications `CategoryTheory.ShortComplex.mapHomologyIso` of that homology
with the underlying modules of continuous cohomology. -/
theorem forget₂_map_map {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep.{v} R G} {Y : TopRep.{v} R H} (φ : H →ₜ* G) (f : TopRep.res φ X ⟶ Y) (n : ℕ) :
    (forget₂ (TopModuleCat R) (ModuleCat R)).map (map φ f n) =
      ((X.homogeneousCochains.sc n).mapHomologyIso
          (forget₂ (TopModuleCat R) (ModuleCat R))).inv ≫
        HomologicalComplex.homologyMap
          (((forget₂ (TopModuleCat R) (ModuleCat R)).mapHomologicalComplex _).map
            (cochainsMap φ f)) n ≫
          ((Y.homogeneousCochains.sc n).mapHomologyIso
            (forget₂ (TopModuleCat R) (ModuleCat R))).hom :=
  (Iso.eq_inv_comp _).2 (ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ n).map (cochainsMap φ f))
    (forget₂ (TopModuleCat R) (ModuleCat R))).symm

end TauCeti.ContinuousCohomology

end
