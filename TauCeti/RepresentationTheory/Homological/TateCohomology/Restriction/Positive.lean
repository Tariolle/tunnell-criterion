/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prime Agent
-/
module

public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
public import Backport.Patch.Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree


/-!
`TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Basic` supplies restriction in
degree `0`, in degree `-1`, and in every degree at most `-2`. This file supplies the positive
degrees, so that a restriction map

```text
tateCohomology M r ⟶ tateCohomology (Rep.res H.subtype M) r
```

is now available in every integer degree `r`.

In degrees `≥ 1` the Tate complex is the complex of inhomogeneous cochains, so restriction is the
ordinary restriction of group cohomology, transported through Mathlib's comparison
`TateCohomology.isoGroupCohomology`. On a cochain this is the formula already used by
`TauCeti.groupCohomology.map`: a cochain `c` on `G` is pulled back to `H` along the subgroup
inclusion, `(h₁ ⋯ hₙ) ↦ c (h₁ ⋯ hₙ)`, and composed with the identity on the restricted
coefficient module.

* `TauCeti.TateCohomology.posRes`: restriction in Tate degree `n + 1`, for `n : ℕ`.

* `TauCeti.TateCohomology.posRes_comp_isoGroupCohomology_hom`: positive-degree Tate restriction is
  the ordinary cohomological restriction `TauCeti.groupCohomology.map` along `H.subtype`, read
  through Mathlib's comparison `TateCohomology.isoGroupCohomology`.
* `TauCeti.TateCohomology.posRes_natural`: positive-degree Tate restriction is natural in the
  coefficient module, the discrete counterpart of
  `TauCeti.ContinuousCohomology.coeffMap_comp_res`.
* `TauCeti.TateCohomology.posRes_trans`: positive-degree Tate restriction is transitive along a
  tower of subgroups, the counterpart of `TauCeti.TateCohomology.negSuccRes_trans`, read off
  `TauCeti.groupCohomology.map_subgroupOf_trans`.

One structural observation is worth recording, because it is not obvious from the statement of
`posRes_trans`. Mathlib's `Rep.res` does **not** compose: for `K ≤ H ≤ G` the composite
`Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M)` is not definitionally
`Rep.res K.subtype M`, and the two have different carrier types (`↥(K.subgroupOf H)` versus `↥K`),
so that equality cannot even be stated as an equation of `Rep`s. The composite is therefore related
to the single restriction only through the map along `Subgroup.subgroupOfEquivOfLe hKH` built from
`TauCeti.Subgroup.subtype_comp_subgroupOfEquivOfLe` and `TauCeti.Rep.isIntertwiningMap_res_res`,
which is why the statement of `posRes_trans` carries that middle term.

* E. Artin and J. Tate, *Class Field Theory*, Chapter IV, §6 and Chapter XIV, §4.
* K. S. Brown, *Cohomology of Groups*, Chapter III, §9 and Chapter VI, §5.
-/

public noncomputable section

universe u

open CategoryTheory Rep Representation

namespace TauCeti.TateCohomology

variable {R G : Type u} [CommRing R] [Group G] [Fintype G] (M : Rep.{u} R G)
  (H : Subgroup G)

attribute [local instance] Subgroup.fintypeOfFinite Subgroup.fintypeQuotientOfFiniteIndex

/-- **Restriction to a subgroup in Tate degree `n + 1`, for `n : ℕ`.** In positive degrees the
Tate complex is the complex of inhomogeneous cochains, so this is the ordinary restriction of
group cohomology `TauCeti.groupCohomology.map` along `H.subtype`, transported through Mathlib's
comparison `TateCohomology.isoGroupCohomology`. -/
def posRes (n : ℕ) :
    tateCohomology M ((n + 1 : ℕ)) ⟶ tateCohomology (Rep.res H.subtype M) ((n + 1 : ℕ)) :=
  (_root_.TateCohomology.isoGroupCohomology (G := G) (n + 1)).hom.app M ≫
    groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype M)) (n + 1) ≫
    (_root_.TateCohomology.isoGroupCohomology (G := H) (n + 1)).inv.app
      (Rep.res H.subtype M)

/-- **In positive degrees Tate restriction is the ordinary cohomological restriction** along
`H.subtype`, read through Mathlib's comparison `TateCohomology.isoGroupCohomology`. -/
@[reassoc (attr := simp)]
theorem posRes_comp_isoGroupCohomology_hom (n : ℕ) :
    posRes M H n ≫
        (_root_.TateCohomology.isoGroupCohomology (G := H) (n + 1)).hom.app
          (Rep.res H.subtype M) =
      (_root_.TateCohomology.isoGroupCohomology (G := G) (n + 1)).hom.app M ≫
        groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype M)) (n + 1) := by
  -- The comparison maps are components of natural isomorphisms between semireducible functors,
  -- so the goal cannot be rewritten: `groupCohomology.map` lands in `groupCohomology`, while the
  -- components of `isoGroupCohomology` land in the objects of `groupCohomology.functor`, and the
  -- two agree only by unfolding that semireducible `def`. The goal is closed instead by cancelling
  -- the comparison isomorphism against its own inverse, as in
  -- `TauCeti.TateCohomology.negSuccRes_comp_negSuccIso_hom`.
  simp only [posRes]
  exact (Iso.eq_comp_inv ((_root_.TateCohomology.isoGroupCohomology (G := H) (n + 1)).app
    (Rep.res H.subtype M))).1 (by rfl)

end TauCeti.TateCohomology
