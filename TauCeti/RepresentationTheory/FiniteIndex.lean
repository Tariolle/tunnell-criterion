/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RepresentationTheory.FiniteIndex
public import TauCeti.RepresentationTheory.RelativeNorm
public import Backport.Patch.Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Backport.Patch.Mathlib.CategoryTheory.Action.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.FiniteDimensional.Basic


/-!
Let `S` be a subgroup of finite index in a group `G`. Coinduction from `S` to `G` is right adjoint
to restriction (`Rep.resCoindAdjunction`), and, because the index is finite, also left adjoint to
it (`Rep.coindResAdjunction`). For a `G`-representation `A` this gives two maps

`A ⟶ Coind_S^G(Res_S A) ⟶ A`,

the unit of the first adjunction, `a ↦ (g ↦ g • a)`, and the counit of the second, the *trace*
`f ↦ ∑ g⁻¹ • f g` over representatives `g` of the right cosets of `S`. Their composite is
multiplication by the index `[G : S]`. This is the identity behind the normalization
`cor ∘ res = [G : S]` of group-cohomological corestriction.

Because the index is finite, induction `Ind_S^G` is identified with coinduction
(`Rep.indCoindIso`), and the same identity holds for the unit `A ⟶ Ind_S^G(Res_S A)` of
restriction–induction followed by the counit `Ind_S^G(Res_S A) ⟶ A` of induction–restriction. That
form is behind the normalization of the transfer in group homology.

* `Subgroup.coindResAdjunction_counit_app_hom_apply`: the trace sums `g⁻¹ • f g` over the
  chosen representatives `g` of the right cosets of `S`.
* `TauCeti.Rep.resCoindAdjunction_unit_app_comp_coindResAdjunction_counit_app`: the composite of
  the unit and the trace is `[G : S] • 𝟙 A`.
* `TauCeti.Rep.resIndAdjunction_unit_app_comp_indResAdjunction_counit_app`: the same identity
  with coinduction replaced by induction, through Mathlib's identification `Rep.indCoindIso`.
* `Rep.coinvariantsMk_coindToInd_unit`: in the `G`-coinvariants of `Ind_S^G(Res_S A)`, the
  unit `A ⟶ Ind_S^G(Res_S A)` sends `a` to the class of `1 ⊗ ∑_{q ∈ G ⧸ S} q⁻¹ • a`, the relative
  transfer `Representation.relTransfer`.
* `Representation.indCoindEquiv`: for a finite-index subgroup, `Rep.indToCoind` as an equivalence
  of representations `ind S.subtype ρ ≃ coind S.subtype ρ`, with no universe constraint.

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter III, §9.
-/

public section

open CategoryTheory

namespace Subgroup

open Rep

universe u v w

variable {k : Type u} {G : Type v} [CommRing k] [Group G] (S : Subgroup G) [S.FiniteIndex]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

end Subgroup

namespace Rep

universe u v t

end Rep

namespace TauCeti

open _root_.Rep

universe u

section Generators

universe v w

end Generators

end TauCeti

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V] {S : Subgroup G}
  [DecidableRel (QuotientGroup.rightRel S)] [S.FiniteIndex]

end Representation

namespace TauCeti.Rep

open _root_.Rep

variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G) [S.FiniteIndex]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

open Classical in
/-- **Unit followed by trace is the index.** For a finite-index subgroup `S ≤ G`, the unit
`A ⟶ Coind_S^G(Res_S A)` of restriction–coinduction followed by the counit
`Coind_S^G(Res_S A) ⟶ A` of coinduction–restriction is multiplication by `[G : S]`. -/
theorem resCoindAdjunction_unit_app_comp_coindResAdjunction_counit_app
    (A : Rep.{u} k G) :
    (resCoindAdjunction k S.subtype).unit.app A ≫ (coindResAdjunction.{u, u, u} k S).counit.app A =
      S.index • 𝟙 A := by
  -- port: proof from TauCeti 3bed7e37
  rw [← Nat.cast_smul_eq_nsmul k]
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun a => ?_))
  simp only [Representation.IntertwiningMap.toLinearMap_apply, coindResAdjunction_counit_app,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  have h : (Hom.hom (indCoindIso (res S.subtype A)).inv)
      ((Hom.hom ((resCoindAdjunction k S.subtype).unit.app A)) a) =
      coindToInd (res S.subtype A) ((Hom.hom ((resCoindAdjunction k S.subtype).unit.app A)) a) :=
    LinearMap.congr_fun (indCoindIso_inv_hom_toLinearMap (res S.subtype A)) _
  -- The trace evaluated on a class `⟦g ⊗ b⟧` is `g⁻¹ • b`; the unit evaluated at `g` is `g • a`.
  have hcounit (g : G) (b : A) : ((indResAdjunction k S.subtype).counit.app A).hom
      (Representation.IndV.mk S.subtype (res S.subtype A).ρ g b) = A.ρ g⁻¹ b := by
    simp [indResAdjunction, indResHomEquiv]
  have hunit (g : G) : (((resCoindAdjunction k S.subtype).unit.app A).hom a).1 g = A.ρ g a := rfl
  rw [h, coindToInd_apply, map_sum]
  refine (Finset.sum_congr rfl (g := fun _ => a) fun q _ => ?_).trans ?_
  · induction q using Quotient.inductionOn with
    | h g =>
      rw [Quotient.liftOn_mk, hcounit, hunit, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
        map_one, Module.End.one_apply]
  · rw [Finset.sum_const, Finset.card_univ, QuotientGroup.card_quotient_rightRel, Rep.smul_hom,
      Representation.IntertwiningMap.smul_apply, Subgroup.index_eq_card, Nat.card_eq_fintype_card,
      Nat.cast_smul_eq_nsmul]
    -- `a` lives in `(𝟭 _).obj A`, so `Rep.hom_id` does not match syntactically; the identity
    -- morphism acts as the identity by definition.
    rfl

open Classical in
/-- **Unit followed by counit is the index, for induction.** For a finite-index subgroup `S ≤ G`,
the unit `A ⟶ Ind_S^G(Res_S A)` of restriction–induction followed by the counit
`Ind_S^G(Res_S A) ⟶ A` of induction–restriction is multiplication by `[G : S]`. -/
@[reassoc]
theorem resIndAdjunction_unit_app_comp_indResAdjunction_counit_app (A : Rep.{u} k G) :
    (resIndAdjunction.{u, u, u} k S).unit.app A ≫ (indResAdjunction k S.subtype).counit.app A =
      S.index • 𝟙 A := by
  rw [resIndAdjunction_unit_app, Category.assoc, ← coindResAdjunction_counit_app]
  exact resCoindAdjunction_unit_app_comp_coindResAdjunction_counit_app S A

end TauCeti.Rep

/-! ### The unit of restriction–induction in coinvariants -/

namespace Rep

variable {k G : Type u} [CommRing k] [Group G]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

-- In the `G`-coinvariants of an induced representation `Ind_S^G A`, the class of `⟦h ⊗ a⟧` does
-- not depend on `h ∈ G`: the element is `h⁻¹` acting on `⟦1 ⊗ a⟧`.

-- In the `G`-coinvariants of an induced representation `Ind_S^G A`, acting by `s ∈ S` on the
-- second factor of `⟦1 ⊗ a⟧` does not change its class: `⟦1 ⊗ s • a⟧ = ⟦s⁻¹ ⊗ a⟧` in `Ind_S^G A`,
-- and `coinvariantsMk_indVMk` removes the `s⁻¹`.

end Rep
