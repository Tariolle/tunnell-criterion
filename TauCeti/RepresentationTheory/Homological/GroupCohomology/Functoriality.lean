/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.Algebra.Homology.Linear
public import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
import Mathlib.Algebra.Algebra.Hom
import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Backport.Patch.Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree


/-!
This file evaluates Mathlib's pullbacks `groupCohomology.mapCocycles₁` and
`groupCohomology.mapCocycles₂` of a `1`-cocycle and a `2`-cocycle along a compatible pair
`(f, φ)` at group elements, without unfolding the cochain map, and characterises the classes in
`H¹(G, A)` that restrict to zero on a subgroup. For a trivial representation `A`, under Mathlib's
identification `H¹(G, A) ≅ Hom(G, A)` the map induced by a group homomorphism `f` is precomposition
with `f`; in particular restriction to a subgroup is restriction of characters.

It also records that `cochainsFunctor k G` and `Hⁿ(G, -)` are additive, `k`-linear functors on
`Rep k G`, so that the map `groupCohomology.map (MonoidHom.id G) φ n` induced by a morphism `φ` of
representations is `k`-linear in `φ`. Consequently a scalar that annihilates `A` annihilates
`Hⁿ(G, A)` in every degree (in particular `Nat.card A` annihilates `Hⁿ(G, A)`), a scalar acting
bijectively on `A` acts bijectively on `Hⁿ(G, A)`, and cohomology commutes with binary biproducts:
if `c` is a biproduct bicone of `A` and `B`, for instance the concrete product
`Rep.binaryBicone A B` on `A × B`, the maps induced by its projections identify `Hⁿ(G, c.pt)` with
`Hⁿ(G, A) × Hⁿ(G, B)`, and the maps induced by its inclusions give the inverse.

* `TauCeti.groupCohomology.mapCocycles₁_apply`: the value of a pulled-back `1`-cocycle.
* `TauCeti.groupCohomology.mapCocycles₂_apply`: the value of a pulled-back `2`-cocycle.
* `TauCeti.groupCohomology.map_id_add`, `TauCeti.groupCohomology.map_id_nsmul` and
  `TauCeti.groupCohomology.map_id_smul`: the map induced on cohomology is `k`-linear in the
  morphism of representations.
* `groupCohomology.nsmul_eq_zero_of_forall_nsmul_eq_zero`,
  `groupCohomology.smul_eq_zero_of_forall_smul_eq_zero` and
  `groupCohomology.natCard_V_nsmul_eq_zero`: scalars annihilating `A` (in particular `Nat.card A`)
  annihilate `Hⁿ(G, A)` in every degree.
* `TauCeti.groupCohomology.smul_bijective` and `TauCeti.groupCohomology.nsmul_bijective`: a
  bijective scalar action on `A` induces a bijective scalar action on `Hⁿ(G, A)`.
* `groupCohomology.resNatTrans_app_H1π_eq_zero_iff`: a class in `H¹(G, A)` restricts to zero on a
  subgroup `S` iff a representing cocycle is a coboundary on `S`.
* `groupCohomology.H1IsoOfIsTrivial_hom_map`: for trivial coefficients, the map on `H¹`
  induced by `f : G →* H` is precomposition of characters with `f`.
* `groupCohomology.map₁_eq_zero_iff_of_isTrivial`: for trivial coefficients, a class maps
  to zero along `f` iff its character vanishes on the image of `f`.
* `CategoryTheory.Limits.BinaryBicone.IsBilimit.groupCohomologyProdEquiv`: the cohomology of a
  biproduct is the product of the cohomologies.
-/

public section

universe u

open CategoryTheory Limits Rep

namespace TauCeti.groupCohomology

open _root_.groupCohomology

variable {k G : Type u} [CommRing k] [Group G]

/-- The pullback of a `2`-cocycle `c` along a compatible pair `(f, φ)` takes the value
`φ (c (f g₁, f g₂))` at `(g₁, g₂)`. Not `@[simp]`: `simp` first rewrites the left-hand side by
Mathlib's `groupCohomology.coe_mapCocycles₂`. -/
theorem mapCocycles₂_apply {H : Type u} [Group H] {A : Rep k H} {B : Rep k G}
    (f : G →* H) (φ : res f A ⟶ B) (c : cocycles₂ A) (q : G × G) :
    (mapCocycles₂ f φ c : G × G → B) q = φ.hom (c (f q.1, f q.2)) :=
  (rfl)

end TauCeti.groupCohomology

namespace groupCohomology

open TauCeti.groupCohomology

variable {k G : Type u} [CommRing k] [Group G]

end groupCohomology

namespace CategoryTheory.Limits.BinaryBicone.IsBilimit

open _root_.groupCohomology TauCeti.groupCohomology

variable {k G : Type u} [CommRing k] [Group G]

section Biproduct

variable {A B : Rep k G} {c : BinaryBicone A B}

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

end Biproduct

end CategoryTheory.Limits.BinaryBicone.IsBilimit
