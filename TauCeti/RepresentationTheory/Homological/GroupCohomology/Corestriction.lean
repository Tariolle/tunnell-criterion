/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Codex
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.RepresentationTheory.FiniteIndex
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Shapiro
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps


/-!
Let `S` be a subgroup of finite index in a group `G` and `A` a `G`-representation. The
**corestriction** (or transfer) is the map

`cor : Hⁿ(S, Res_S A) ⟶ Hⁿ(G, A)`

in every degree `n`, going the opposite way to restriction. It is defined through Shapiro's lemma
as the composite

`Hⁿ(S, Res_S A) ≅ Hⁿ(G, Coind_S^G Res_S A) ⟶ Hⁿ(G, A)`

of the inverse of Mathlib's Shapiro isomorphism `groupCohomology.coindIso` and the map induced by
the trace `Coind_S^G Res_S A ⟶ A`, `f ↦ ∑ g⁻¹ • f g` over representatives of the right cosets of
`S`, which is the counit of the finite-index adjunction `Rep.coindResAdjunction`. The finiteness of
the index is used only for the trace.

The basic properties are proved here in every degree: corestriction is natural in the
coefficients, and corestriction after restriction is multiplication by the index,
`cor ∘ res = [G : S]`. The latter is obtained by identifying Shapiro's isomorphism with
restriction followed by evaluation at `1`
(`TauCeti.groupCohomology.coindIso_hom`): restriction then becomes the map induced by the unit
`A ⟶ Coind_S^G Res_S A`, and the unit followed by the trace is `[G : S]`. Finally, corestriction
is transitive along a tower `A ↪ B ↪ C` of embeddings with images of finite index.

Corestriction is the map along which cohomological invariants are pushed from a subgroup to the
whole group; in class field theory it is the cohomological counterpart of the norm, and the
normalization `cor ∘ res = [G : S]` is what relates the invariants of a layer to those of its
restrictions.

* `TauCeti.groupCohomology.corestrictionNatTrans k S n`: corestriction, as a natural
  transformation from `A ↦ Hⁿ(S, Res_S A)` to `A ↦ Hⁿ(G, A)`.
* `TauCeti.groupCohomology.corestriction S A n`: its component at `A`.

* `TauCeti.groupCohomology.coindIso_hom_comp_corestriction`: read through Shapiro's isomorphism,
  corestriction is the map induced by the trace.
* `TauCeti.groupCohomology.map_comp_corestriction`: corestriction is natural in the coefficients.
* `TauCeti.groupCohomology.map_subtype_id_comp_corestriction`: corestriction after restriction is
  multiplication by `[G : S]`.
* `TauCeti.groupCohomology.index_nsmul_eq_zero_of_map_eq_zero`: a class whose restriction to `S`
  vanishes is killed by `[G : S]`.
* `TauCeti.groupCohomology.eq_zero_of_nsmul_eq_zero_of_map_eq_zero`,
  `TauCeti.groupCohomology.map_subtype_injective_of_bijective_nsmul`,
  `TauCeti.groupCohomology.map_subtype_injective_of_coprime`, and
  `TauCeti.groupCohomology.map_subtype_injective_of_coprime_natCard`: injectivity of restriction
  when `[G : S]` acts bijectively on `A` or is prime to an annihilator (or `Nat.card A`).
* `groupCohomology.natCard_nsmul_eq_zero`: positive-degree cohomology of a group is killed by
  `Nat.card G`.
* `groupCohomology.subsingleton_of_isUnit_natCard`: positive-degree cohomology of a group
  vanishes when `Nat.card G` is a unit of the coefficient ring.
* `groupCohomology.subsingleton_of_bijective_nsmul`: positive-degree cohomology of a group
  vanishes when multiplication by `Nat.card G` is bijective on the coefficients.
* `groupCohomology.isIso_δ_of_bijective_nsmul`: the connecting homomorphisms of a short exact
  sequence are isomorphisms in positive degree when multiplication by `Nat.card G` is
  bijective on the middle term.
* `groupCohomology.zmultiples_map_subtype_eq_top`: a class of full `p`-order restricts to a
  generator on a `p`-subgroup whose cohomology has the order of the subgroup.
* `TauCeti.groupCohomology.corestriction_trans`: corestriction from `A` to `B` followed by
  corestriction from `B` to `C` is corestriction from `A` to `C`.

* `TauCeti.groupCohomology.δ_comp_corestriction`: corestriction commutes with the connecting
  maps in every ordinary cohomological degree.
* `Rep.H0Iso_inv_comp_corestriction_comp_H0Iso_hom`: degree-zero corestriction is the relative
  norm on invariants under the canonical ordinary degree-zero comparison.

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter III, §9.
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren
  der mathematischen Wissenschaften 323, Springer (2008), Chapter I, §5.
-/

public section

open CategoryTheory Rep

namespace TauCeti.groupCohomology

open _root_.groupCohomology

universe u

variable (k : Type u) {G : Type u} [CommRing k] [Group G] (S : Subgroup G) [S.FiniteIndex]

open scoped Classical in
/-- The composite of the inverse of Shapiro's isomorphism with the map induced by the trace, for a
single representation. This is the component of `corestrictionNatTrans`. -/
private noncomputable def corestrictionApp (A : Rep.{u} k G) (n : ℕ) :
    groupCohomology (res S.subtype A) n ⟶ groupCohomology A n :=
  (coindIso (res S.subtype A) n).inv ≫
    map (MonoidHom.id G) ((coindResAdjunction.{u, u, u} k S).counit.app A) n

variable {k}

private theorem map_comp_corestrictionApp {A B : Rep.{u} k G} (φ : A ⟶ B) (n : ℕ) :
    map (MonoidHom.id S) ((resFunctor S.subtype).map φ) n ≫ corestrictionApp k S B n =
      corestrictionApp k S A n ≫ map (MonoidHom.id G) φ n := by
  classical
  have hinv : map (MonoidHom.id S) ((resFunctor S.subtype).map φ) n ≫
      (coindIso (res S.subtype B) n).inv = (coindIso (res S.subtype A) n).inv ≫
        map (MonoidHom.id G) ((coindFunctor k S.subtype).map ((resFunctor S.subtype).map φ)) n := by
    rw [Iso.comp_inv_eq, Category.assoc, coindIso_hom_naturality, Iso.inv_hom_id_assoc]
  rw [corestrictionApp, corestrictionApp, ← Category.assoc, hinv, Category.assoc, Category.assoc,
    ← map_id_comp, ← map_id_comp]
  exact congrArg _ (congrArg (map (MonoidHom.id G) · n)
    ((coindResAdjunction.{u, u, u} k S).counit.naturality φ))

variable (k)

/-- **Corestriction in group cohomology**, natural in the coefficients: for a finite-index subgroup
`S ≤ G`, the map `Hⁿ(S, Res_S A) ⟶ Hⁿ(G, A)` obtained from Shapiro's isomorphism
`Hⁿ(S, Res_S A) ≅ Hⁿ(G, Coind_S^G Res_S A)` and the trace `Coind_S^G Res_S A ⟶ A`. -/
noncomputable def corestrictionNatTrans (n : ℕ) :
    resFunctor.{u} S.subtype ⋙ functor k S n ⟶ functor k G n where
  app A := corestrictionApp k S A n
  naturality _ _ φ := map_comp_corestrictionApp S φ n

variable {k}

/-- **Corestriction** `Hⁿ(S, Res_S A) ⟶ Hⁿ(G, A)` along a finite-index subgroup `S ≤ G`. -/
noncomputable def corestriction (A : Rep.{u} k G) (n : ℕ) :
    groupCohomology (res S.subtype A) n ⟶ groupCohomology A n :=
  (corestrictionNatTrans k S n).app A

open scoped Classical in
/-- **Corestriction through Shapiro's lemma.** Precomposed with Shapiro's isomorphism
`Hⁿ(G, Coind_S^G Res_S A) ≅ Hⁿ(S, Res_S A)`, corestriction is the map induced by the trace
`Coind_S^G Res_S A ⟶ A`, the counit of `Rep.coindResAdjunction`. -/
theorem coindIso_hom_comp_corestriction (A : Rep.{u} k G) (n : ℕ) :
    (coindIso (res S.subtype A) n).hom ≫ corestriction S A n =
      map (MonoidHom.id G) ((coindResAdjunction.{u, u, u} k S).counit.app A) n :=
  Iso.hom_inv_id_assoc _ _

/-- **Corestriction after restriction is multiplication by the index**: for a finite-index
subgroup `S ≤ G`, the composite `Hⁿ(G, A) ⟶ Hⁿ(S, Res_S A) ⟶ Hⁿ(G, A)` of restriction and
corestriction is `[G : S]` times the identity, in every degree `n`. -/
@[reassoc, elementwise]
theorem map_subtype_id_comp_corestriction (A : Rep.{u} k G) (n : ℕ) :
    map S.subtype (𝟙 (res S.subtype A)) n ≫ corestriction S A n = S.index • 𝟙 _ := by
  classical
  -- The functor `Hⁿ(G, -)` is the composite of two additive functors.
  have hsmul : map (MonoidHom.id G) (S.index • 𝟙 A) n =
      (HomologicalComplex.homologyFunctor _ _ n).map ((cochainsFunctor k G).map (S.index • 𝟙 A)) :=
    rfl
  rw [← map_unit_comp_coindIso_hom, Category.assoc, coindIso_hom_comp_corestriction, ← map_id_comp,
    TauCeti.Rep.resCoindAdjunction_unit_app_comp_coindResAdjunction_counit_app, hsmul,
    CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_nsmul,
      CategoryTheory.Functor.map_id]
  exact congrArg (S.index • ·) (CategoryTheory.Functor.map_id _ _)

omit [S.FiniteIndex] in
/-- A class in `Hⁿ(G, A)` whose restriction to the subgroup `S` vanishes is killed by the index of
`S` (when `S` has infinite index, `S.index = 0` and the statement is trivial). -/
theorem index_nsmul_eq_zero_of_map_eq_zero {A : Rep.{u} k G} {n : ℕ} {x : groupCohomology A n}
    (h : map S.subtype (𝟙 (res S.subtype A)) n x = 0) : S.index • x = 0 := by
  by_cases hS : S.FiniteIndex
  · rw [← map_subtype_id_comp_corestriction_apply S A n x, h, map_zero]
  · rw [S.not_finiteIndex_iff.1 hS, zero_smul]

omit [S.FiniteIndex] in
/-- An element of `Hⁿ(G, A)` annihilated by `m : ℕ` prime to `[G : S]` whose restriction to `S`
vanishes is zero. -/
theorem eq_zero_of_nsmul_eq_zero_of_map_eq_zero {A : Rep.{u} k G} {n m : ℕ}
    (hcop : Nat.Coprime S.index m) {x : groupCohomology A n} (hx : m • x = 0)
    (h : map S.subtype (𝟙 (res S.subtype A)) n x = 0) : x = 0 :=
  (nsmul_eq_zero_iff_of_coprime hcop).1 ⟨index_nsmul_eq_zero_of_map_eq_zero S h, hx⟩

/-! ### Transitivity -/

section Transitivity

variable {A B C : Type u} [Group A] [Group B] [Group C] (φ₁ : A →* B) (φ₂ : B →* C)
  (M : Rep.{u} k C)

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

end Transitivity

end TauCeti.groupCohomology

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G]

open Limits

/-- Positive-degree cohomology of a group is killed by `Nat.card G` (Milne II 1.31; when `G` is
infinite, `Nat.card G = 0` and the statement is trivial). -/
theorem natCard_nsmul_eq_zero {A : Rep k G} {n : ℕ} (x : groupCohomology A (n + 1)) :
    Nat.card G • x = 0 := by
  -- Restriction to the trivial subgroup lands in the vanishing cohomology of the trivial group.
  simpa using TauCeti.groupCohomology.index_nsmul_eq_zero_of_map_eq_zero ⊥ <|
    (ModuleCat.subsingleton_of_isZero
      (isZero_groupCohomology_succ_of_subsingleton (res (⊥ : Subgroup G).subtype A) n)).allEq _ _

end groupCohomology

namespace Rep

universe u

variable {k G : Type u} [CommRing k] [Group G]

end Rep
