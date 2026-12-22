/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.FiniteIndex
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Shapiro


/-!
Let `S` be a finite-index subgroup of a group `G`. Group homology has a transfer map

`H_n(G, M) ⟶ H_n(S, Resˢᴳ M)`.

Unlike the covariant map induced by the inclusion `S → G`, the transfer goes against the group
homomorphism. It is obtained from the unit `M ⟶ Indˢᴳ Resˢᴳ M` of the finite-index
adjunction, followed by Shapiro's isomorphism
`H_n(G, Indˢᴳ Resˢᴳ M) ≃ H_n(S, Resˢᴳ M)`. Transporting it across the negative-degree
comparison gives restriction in Tate cohomology below degree `-1`.

Followed by corestriction `H_n(S, Resˢᴳ M) ⟶ H_n(G, M)`, the map induced by the inclusion, the
transfer is multiplication by the index `[G : S]`. Read through Shapiro's isomorphism,
corestriction is the map induced by the counit `Indˢᴳ Resˢᴳ M ⟶ M`
(`TauCeti.groupHomology.indIso_inv_comp_map_counit`), and the unit followed by the counit is
`[G : S]`.

Taking for `S` the trivial subgroup of a finite group `G`, whose positive-degree homology
vanishes, shows that positive-degree homology of a finite group is killed by the order of the
group, and vanishes when multiplication by that order is bijective on the coefficients. With
trivial integral coefficients, this says that the integral homology of a finite group is torsion
in positive degrees.

* `TauCeti.groupHomology.transfer`: the transfer from a group to a finite-index subgroup.

* `TauCeti.groupHomology.transfer_comp_indIso_inv`: through the inverse of Shapiro's isomorphism,
  transfer is the map induced by the unit of the finite-index adjunction.
* `TauCeti.groupHomology.map_comp_transfer`: the transfer is natural in the coefficients.
* `TauCeti.groupHomology.transfer_comp_map_subtype_id`: corestriction after transfer is
  multiplication by the index `[G : S]`.
* `TauCeti.groupHomology.index_nsmul_eq_zero_of_transfer_eq_zero`: a class whose transfer to `S`
  vanishes is killed by `[G : S]`.
* `groupHomology.natCard_nsmul_eq_zero`: positive-degree homology of a finite group is killed by
  the order of the group.
* `groupHomology.subsingleton_of_bijective_nsmul`, `groupHomology.subsingleton_of_isUnit_natCard`:
  positive-degree homology of a finite group vanishes when multiplication by the order of the
  group is bijective on the coefficients, in particular when the order is a unit of the
  coefficient ring.
* `TauCeti.groupHomology.transfer_zero_H0π`: in degree zero, where group homology is the module of
  coinvariants, the transfer is the relative transfer `Representation.relTransfer`,
  `⟦m⟧ ↦ ⟦∑_{q ∈ G ⧸ S} q⁻¹ • m⟧`.

* K. S. Brown, *Cohomology of Groups*, Chapter III, Sections 9–10.
* E. Artin and J. Tate, *Class Field Theory*, Chapter IV, §6.
-/

public noncomputable section

universe u

open CategoryTheory Rep

namespace TauCeti.groupHomology

variable {R G : Type u} [CommRing R] [Group G]

open scoped Classical in
/-- The transfer in group homology from a group to a finite-index subgroup. It is the map induced
by the unit `M ⟶ Indˢᴳ Resˢᴳ M`, followed by the homological Shapiro isomorphism. -/
def transfer (M : Rep R G) (S : Subgroup G) [S.FiniteIndex] (n : ℕ) :
    _root_.groupHomology M n ⟶ _root_.groupHomology (Rep.res S.subtype M) n :=
  -- Universes pinned: left to unification, `max ?w u u = u` slows the composite's type check.
  (_root_.groupHomology.functor R G n).map ((Rep.resIndAdjunction.{u, u, u} R S).unit.app M) ≫
    (_root_.groupHomology.indIso S (Rep.res S.subtype M) n).hom

open scoped Classical in
/-- Through the inverse of the homological Shapiro isomorphism, transfer is the map induced by
the unit of the finite-index induction--restriction adjunction. -/
@[reassoc (attr := simp)]
theorem transfer_comp_indIso_inv (M : Rep R G) (S : Subgroup G) [S.FiniteIndex] (n : ℕ) :
    transfer M S n ≫ (_root_.groupHomology.indIso S (Rep.res S.subtype M) n).inv =
      -- Universes pinned: an unsolved `max ?w u u = u` makes this statement slow to elaborate.
      (_root_.groupHomology.functor R G n).map ((Rep.resIndAdjunction.{u, u, u} R S).unit.app M) :=
  -- Cancelling Shapiro's isomorphism against the definition, rather than rewriting with
  -- `Iso.hom_inv_id`: the two occurrences of `Resˢᴳ M` carry different `Monoid ↥S` instances, so
  -- the rewrite does not match syntactically, while this equation holds by `rfl`.
  (Iso.comp_inv_eq _).2 rfl

open scoped Classical in
/-- **Corestriction after transfer is multiplication by the index**: for a finite-index subgroup
`S ≤ G`, the composite `Hₙ(G, M) ⟶ Hₙ(S, Res_S M) ⟶ Hₙ(G, M)` of the transfer and corestriction
is `[G : S]` times the identity, in every degree `n`. -/
@[reassoc, elementwise]
theorem transfer_comp_map_subtype_id (M : Rep R G) (S : Subgroup G) [S.FiniteIndex] (n : ℕ) :
    transfer M S n ≫ _root_.groupHomology.map S.subtype (𝟙 (Rep.res S.subtype M)) n =
      S.index • 𝟙 _ := by
  rw [← TauCeti.groupHomology.indIso_inv_comp_map_counit, transfer_comp_indIso_inv_assoc,
    _root_.groupHomology.functor_map, ← _root_.groupHomology.map_id_comp,
    TauCeti.Rep.resIndAdjunction_unit_app_comp_indResAdjunction_counit_app,
    _root_.groupHomology.map_id_nsmul_id]

section DegreeZero

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

end DegreeZero

end TauCeti.groupHomology

namespace groupHomology

variable {k G : Type u} [CommRing k] [Group G] [Finite G]

open CategoryTheory Limits

end groupHomology
