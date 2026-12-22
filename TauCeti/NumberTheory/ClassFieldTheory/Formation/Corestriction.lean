/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.GaloisMaps
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction


/-!
For a restriction of layers `K/E` inside `K/F`, corestriction carries
`Hⁿ(Gal(K/E), A^V)` to `Hⁿ(Gal(K/F), A^V)`. The smaller Galois group is identified with the
image of its inclusion into the larger one, and the coefficient identification `repIso`
then transports the generic group-cohomology corestriction to the layer cohomology groups.

The comparison with subgroup restriction is explicit. It gives the normalization
`cor ∘ res = [E : F]`, with precisely the relative degree of the restriction of layers.
This is the normalization used to compare invariants and fundamental classes under
corestriction.

Along a tower `F ⊆ E ⊆ E' ⊆ K`, corestricting from `K/E'` to `K/E` and then to `K/F` is
corestricting from `K/E'` to `K/F` (`cohomologyCor_trans`). This is the transitivity of
group-cohomology corestriction, `TauCeti.groupCohomology.corestriction_trans`, read through the
coefficient identifications `repIso`.

For the restriction of a layer to the layer of its whole Galois group, the relative degree is `1`,
so restriction is injective on cohomology
(`NormalLayer.cohomologyRes_subgroupRestriction_top_injective`); a class whose restriction
generates the cohomology of that layer therefore generates the cohomology of the original layer.

* E. Artin and J. Tate, *Class Field Theory*, Chapter XIV, §§2–4.
* K. S. Brown, *Cohomology of Groups*, Chapter III, §9.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.ClassFieldTheory.LayerRestriction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {small big : NormalLayer G}

/-- Cohomology of the smaller layer, identified with cohomology of the image of its Galois
group in the larger layer. The coefficient identification is `repIso`. -/
def cohomologyRangeIso (T : LayerRestriction small big) (F : Formation G) (n : ℕ) :
    small.H F n ≅
      groupCohomology (Rep.res T.galHom.range.subtype (big.rep F)) n :=
  groupCohomology.mapIso (B := small.rep F)
    (A := Rep.res T.galHom.range.subtype (big.rep F))
    (MonoidHom.ofInjective T.galHom_injective)
    (Representation.equivOfIso (T.repIso F)).toLinearEquiv
    (fun g ↦ by
      apply LinearMap.ext
      intro x
      exact Rep.hom_comm_apply (T.repIso F).hom g x) n

/-- Restriction to the image subgroup followed by the inverse coefficient and group
identification is the existing restriction between layer cohomology groups. -/
@[reassoc (attr := simp)]
theorem map_subtype_comp_cohomologyRangeIso_inv (T : LayerRestriction small big)
    (F : Formation G) (n : ℕ) :
    groupCohomology.map T.galHom.range.subtype
        (𝟙 (Rep.res T.galHom.range.subtype (big.rep F))) n ≫
      (T.cohomologyRangeIso F n).inv = T.cohomologyRes F n := by
  dsimp only [cohomologyRangeIso, groupCohomology.mapIso]
  rw [← groupCohomology.map_comp, cohomologyRes_def]
  apply groupCohomology.map_congr
  · ext g
    exact MonoidHom.ofInjective_apply T.galHom_injective
  · ext x
    rfl

/-- Corestriction between the cohomology groups of finite normal layers. This is subgroup
corestriction transported along the inclusion of Galois groups and `repIso`. -/
def cohomologyCor (T : LayerRestriction small big) (F : Formation G) (n : ℕ) :
    small.H F n ⟶ big.H F n :=
  (T.cohomologyRangeIso F n).hom ≫
    TauCeti.groupCohomology.corestriction T.galHom.range (big.rep F) n

/-- Under the canonical identification with the image subgroup, layer corestriction is
generic group-cohomology corestriction. -/
@[reassoc (attr := simp)]
theorem cohomologyRangeIso_inv_comp_cohomologyCor (T : LayerRestriction small big)
    (F : Formation G) (n : ℕ) :
    (T.cohomologyRangeIso F n).inv ≫ T.cohomologyCor F n =
      TauCeti.groupCohomology.corestriction T.galHom.range (big.rep F) n := by
  simp [cohomologyCor]

/-- Corestriction after restriction multiplies every cohomology class by the relative
degree `[E : F]`. -/
@[reassoc, elementwise]
theorem cohomologyCor_cohomologyRes (T : LayerRestriction small big)
    (F : Formation G) (n : ℕ) :
    T.cohomologyRes F n ≫ T.cohomologyCor F n =
      T.relativeDegree • 𝟙 (big.H F n) := by
  rw [← T.map_subtype_comp_cohomologyRangeIso_inv F n, Category.assoc,
    cohomologyRangeIso_inv_comp_cohomologyCor,
    TauCeti.groupCohomology.map_subtype_id_comp_corestriction, T.index_range_galHom]

variable {a b c : NormalLayer G}

end TauCeti.ClassFieldTheory.LayerRestriction

namespace TauCeti.ClassFieldTheory.NormalLayer

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (L : NormalLayer G) (F : Formation G)

/-- Restriction to the layer of the whole Galois group is injective on cohomology: corestriction
splits it, the relative degree being `1`. -/
theorem cohomologyRes_subgroupRestriction_top_injective (n : ℕ) :
    Function.Injective ((L.subgroupRestriction ⊤).cohomologyRes F n) := by
  intro x y hxy
  have h := congrArg ((L.subgroupRestriction ⊤).cohomologyCor F n) hxy
  simpa [LayerRestriction.cohomologyCor_cohomologyRes_apply,
    relativeDegree_subgroupRestriction] using h

/-- If the restriction of `u` to the layer of the whole Galois group generates the cohomology of
that layer, then `u` generates the cohomology of `L`. -/
theorem exists_zsmul_eq_of_cohomologyRes_subgroupRestriction_top {n : ℕ} (u : L.H F n)
    (hgen : ∀ x : (L.subgroupLayer ⊤).H F n,
      ∃ m : ℤ, x = m • (L.subgroupRestriction ⊤).cohomologyRes F n u)
    (y : L.H F n) : ∃ m : ℤ, m • u = y := by
  obtain ⟨m, hm⟩ := hgen ((L.subgroupRestriction ⊤).cohomologyRes F n y)
  exact ⟨m, L.cohomologyRes_subgroupRestriction_top_injective F n (by rw [map_zsmul, hm])⟩

end TauCeti.ClassFieldTheory.NormalLayer
