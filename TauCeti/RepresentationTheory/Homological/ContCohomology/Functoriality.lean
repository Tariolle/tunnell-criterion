/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import Mathlib.RepresentationTheory.Continuous.TopRep
public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Action.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.RepresentationTheory.Continuous.Basic


/-!
Mathlib's `ContinuousCohomology.map` is functoriality for a *compatible pair*: a continuous
homomorphism `φ : H →ₜ* G` together with a morphism `f : TopRep.res φ X ⟶ Y` induces
`Hⁿ(G, X) ⟶ Hⁿ(H, Y)`. This file names the three instances of that construction which the rest of
the continuous-cohomology theory uses, each with its composition law:

* **coefficient maps**, at `φ = id`, which package the carrier as a functor
  `continuousCohomologyFunctor`;
* **restriction** along the inclusion of an arbitrary subgroup, carrying the subspace topology;
* **inflation** along a quotient map `G → G ⧸ N` for a normal subgroup `N`, with the invariants
  `Xᴺ` of `TopRep.quotientToInvariants` as coefficients.

Each of the three carries its defining equation — `coeffMap_def`, `res_def` and `infl_def` — which
identifies it with the compatible pair it specialises `ContinuousCohomology.map` at.

Restriction and inflation are natural in the coefficients, and this is recorded by the two natural
transformations `resNatTrans` and `inflNatTrans`, matching the shape of Mathlib's discrete
`groupCohomology.resNatTrans` and `groupCohomology.infNatTrans`.

* `TauCeti.ContinuousCohomology.coeffMap`, `TauCeti.ContinuousCohomology.res`,
  `TauCeti.ContinuousCohomology.infl`: the three named instances of `ContinuousCohomology.map`.
* `TauCeti.ContinuousCohomology.resLE`: restriction along the inclusion of a subgroup into a
  larger subgroup.
* `TauCeti.ContinuousCohomology.continuousCohomologyFunctor`: `Hⁿ(G, -)` as a functor.
* `TauCeti.ContinuousCohomology.resNatTrans`, `TauCeti.ContinuousCohomology.inflNatTrans`.
* `TauCeti.ContinuousCohomology.shiftedResolutionMap`: the chain map of shifted coinduced
  resolutions induced by a coefficient morphism.
* `TauCeti.ContinuousCohomology.shiftedResolutionResMap`: the chain map from the restricted
  shifted coinduced resolution of `X` to that of `Y` induced by a compatible pair.

* `TauCeti.ContinuousCohomology.resolutionMap_d_apply` and
  `TauCeti.ContinuousCohomology.resolutionMap_ρ_apply`: the map of a compatible pair on the
  coinduced resolutions commutes with the differentials and intertwines the group actions, on
  elements.
* `TauCeti.ContinuousCohomology.resolutionMap_injective` and
  `TauCeti.ContinuousCohomology.cochainsMap_f_injective`: a surjective group map paired with an
  injective coefficient map induces injective maps on resolutions and homogeneous cochains.
* `TauCeti.ContinuousCohomology.resolutionMap_id_apply_of_comp_eq` and
  `TauCeti.ContinuousCohomology.cochainsMap_id_apply_of_comp_eq`: elementwise composition of
  coefficient maps on resolutions and homogeneous cochains.
* `TauCeti.ContinuousCohomology.coeffMap_comp`,
  `TauCeti.ContinuousCohomology.res_comp_res`, `TauCeti.ContinuousCohomology.res_comp_resLE`,
  `TauCeti.ContinuousCohomology.resLE_comp_resLE` and
  `TauCeti.ContinuousCohomology.infl_comp_infl`: the composition laws of the named maps;
  `TauCeti.ContinuousCohomology.resLE_refl`: restriction along the identity inclusion is the
  identity.
* `TauCeti.ContinuousCohomology.coeffMap_comp_res`,
  `TauCeti.ContinuousCohomology.coeffMap_comp_resLE` and
  `TauCeti.ContinuousCohomology.coeffMap_comp_infl`: naturality of restriction and of inflation in
  the coefficients.
* `TauCeti.ContinuousCohomology.map_comp_coeffMap`: the map of a compatible pair is natural in
  the coefficients, under simultaneous change of group and coefficients.
* `TauCeti.ContinuousCohomology.map_congr`: two compatible pairs that agree induce the same map.
* `TauCeti.ContinuousCohomology.homologyMap_shiftedResolutionMap`: coefficient maps are induced
  by `shiftedResolutionMap` on the cohomology of invariants.
* `TauCeti.ContinuousCohomology.iCycles_cocyclesMap_one_apply` and
  `TauCeti.ContinuousCohomology.iCycles_cocyclesMap_two_apply`: evaluation of mapped homogeneous
  cocycles in degrees one and two.
-/

public section

open CategoryTheory

namespace TauCeti

namespace ContinuousCohomology

open _root_.ContinuousCohomology

universe u v w

section ResolutionMapApply

open TopRep

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G H : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →ₜ* G)
  {X : TopRep.{max v w} R G} {Y : TopRep.{max v w} R H}

end ResolutionMapApply

section ResolutionMaps

open TopRep

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y : TopRep.{max v w} R G}

end ResolutionMaps

section ResolutionResMap

open TopRep

variable {k : Type u} [Ring k] [TopologicalSpace k]
  {G H : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →ₜ* G)
  {X : TopRep.{max v w} k G} {Y : TopRep.{max v w} k H}

end ResolutionResMap

section InjectiveResolutionMap

variable {k : Type u} [Ring k] [TopologicalSpace k]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (φ : G →ₜ* H) {Y : TopRep.{max v w} k H} {X : TopRep.{max v w} k G}
  (ι : TopRep.res φ Y ⟶ X)

/-- A surjective group map and an injective coefficient pair induce injective maps on every term
of the coinduced resolutions. -/
theorem resolutionMap_injective (hφ : Function.Surjective φ) (hι : Function.Injective ι.hom) :
    ∀ n : ℕ, Function.Injective (resolutionMap φ ι n).hom
  | 0 => hι
  | n + 1 => fun F F' h ↦ by
    ext q
    obtain ⟨g, rfl⟩ := hφ q
    exact resolutionMap_injective hφ hι n (DFunLike.congr_fun h g)

/-- The map on homogeneous cochains induced by a surjective group map and an injective coefficient
pair is injective in every degree. -/
theorem cochainsMap_f_injective (hφ : Function.Surjective φ)
    (hι : Function.Injective ι.hom) (n : ℕ) :
    Function.Injective ((cochainsMap φ ι).f n) := fun _ _ h ↦
  Subtype.ext (resolutionMap_injective φ ι hφ hι (n + 1) (congrArg Subtype.val h))

end InjectiveResolutionMap

section Composition

variable {k : Type u} [Ring k] [TopologicalSpace k]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

end Composition

variable (R : Type u) [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable {R} in
/-- Two compatible pairs with equal homomorphisms and equal coefficient maps induce the same map on
continuous cohomology; the continuous counterpart of `groupCohomology.map_congr`. -/
theorem map_congr {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep R G} {Y : TopRep R H} {φ ψ : H →ₜ* G} (hφ : φ = ψ)
    {f : TopRep.res (φ : H →* G) X ⟶ Y} {g : TopRep.res (ψ : H →* G) X ⟶ Y} (hfg : HEq f g)
    (n : ℕ) :
    _root_.ContinuousCohomology.map φ f n = _root_.ContinuousCohomology.map ψ g n := by
  subst hφ
  rw [eq_of_heq hfg]

section CoeffMap

variable {R}

/-- A coefficient map: the map on continuous cohomology induced by a morphism of topological
`G`-representations. It is the instance of `ContinuousCohomology.map` at `φ = id`. -/
noncomputable def coeffMap {X Y : TopRep R G} (f : X ⟶ Y) (n : ℕ) :
    continuousCohomology n X ⟶ continuousCohomology n Y :=
  _root_.ContinuousCohomology.map (X := X) (ContinuousMonoidHom.id G) f n

-- Not `@[simp]`: `coeffMap` is the intended normal form, and this lemma unfolds it.
/-- The defining equation of `coeffMap`: it is `ContinuousCohomology.map` at `φ = id`. -/
theorem coeffMap_def {X Y : TopRep R G} (f : X ⟶ Y) (n : ℕ) :
    coeffMap f n = _root_.ContinuousCohomology.map (X := X) (ContinuousMonoidHom.id G) f n :=
  (rfl)

/-- Coefficient maps preserve identities. -/
@[simp]
theorem coeffMap_id (X : TopRep R G) (n : ℕ) : coeffMap (𝟙 X) n = 𝟙 _ :=
  _root_.ContinuousCohomology.map_id X n

/-- Coefficient maps preserve composition. -/
@[reassoc]
theorem coeffMap_comp {X Y Z : TopRep R G} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    coeffMap (f ≫ g) n = coeffMap f n ≫ coeffMap g n :=
  _root_.ContinuousCohomology.map_comp (X := X) (ContinuousMonoidHom.id G)
    (ContinuousMonoidHom.id G) f g n

/-- **Naturality of compatible-pair maps in the coefficients**: for compatible pairs `(φ, f)` and
`(φ, f')` and coefficient morphisms `a`, `b` forming a commutative square
`res φ a ≫ f' = f ≫ b`, the induced maps satisfy `map φ f ≫ coeffMap b = coeffMap a ≫ map φ f'`. -/
@[reassoc]
theorem map_comp_coeffMap {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X X' : TopRep R G} {Y Y' : TopRep R H} (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y)
    (f' : TopRep.res (φ : H →* G) X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (h : (TopRep.resFunctor (φ : H →* G)).map a ≫ f' = f ≫ b) (n : ℕ) :
    _root_.ContinuousCohomology.map φ f n ≫ coeffMap b n =
      coeffMap a n ≫ _root_.ContinuousCohomology.map φ f' n := by
  rw [coeffMap_def, coeffMap_def,
    ← _root_.ContinuousCohomology.map_comp φ (ContinuousMonoidHom.id H) f b n,
    ← _root_.ContinuousCohomology.map_comp (ContinuousMonoidHom.id G) φ a f' n]
  -- Both composite group homomorphisms are `φ`, and the coefficient square is `h`.
  exact map_congr (ContinuousMonoidHom.ext fun _ ↦ rfl) (heq_of_eq h.symm) n

end CoeffMap

variable (G)

-- Exposed: the generated `@[simps]` field lemmas are `rfl`-proofs about this body.
/-- The `n`-th continuous cohomology of a topological group `G` as a functor in the coefficients.
Its action on morphisms is `coeffMap`; the continuous counterpart of `groupCohomology.functor`. -/
@[expose, simps]
noncomputable def continuousCohomologyFunctor (n : ℕ) : TopRep R G ⥤ TopModuleCat R where
  obj X := continuousCohomology n X
  map f := coeffMap f n
  map_id X := coeffMap_id X n
  map_comp f g := coeffMap_comp f g n

variable {G}

section Res

variable (S : Subgroup G)

variable {R}

-- Not `@[simp]`: `res` is the intended normal form, and this lemma unfolds it.

end Res

section ResLE

variable {R} {H S : Subgroup G}

-- Not `@[simp]`: `resLE` is the intended normal form, and this lemma unfolds it.

end ResLE

section Infl

variable (N : Subgroup G) [N.Normal]

variable {R}

-- Not `@[simp]`: `infl` is the intended normal form, and this lemma unfolds it.

end Infl

section Elementwise

variable {R} {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep R G} {Y : TopRep R H} (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y)

/-- The map induced by a compatible pair on the `(i + 1)`-st term of the coinduced resolution,
evaluated at a point of `H`: it is the map induced on the `i`-th term, applied to the value at the
image point, `(F ↦ f ∘ F ∘ φ)` read one level down. -/
@[simp]
theorem resolutionMap_succ_apply (i : ℕ) (F : (TopRep.resolutionX X (i + 1)).V) (h : H) :
    ((_root_.ContinuousCohomology.resolutionMap φ f (i + 1)) F :
        C(H, (TopRep.resolutionX Y i).V)) h =
      (_root_.ContinuousCohomology.resolutionMap φ f i) (F (φ h)) :=
  rfl

/-- The underlying resolution element of the image of a homogeneous cochain under the cochain map
of a compatible pair is the image of its underlying element under the resolution map. -/
theorem coe_cochainsMap_f_apply (i : ℕ) (v : (TopRep.homogeneousCochains X).X i) :
    Subtype.val ((_root_.ContinuousCohomology.cochainsMap φ f).f i v) =
      (_root_.ContinuousCohomology.resolutionMap φ f (i + 1)) v.val :=
  rfl

end Elementwise

end ContinuousCohomology

end TauCeti
