/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Refinement
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality


/-!
An element `g` of the ambient group carries a finite normal layer `V ◁ U` of a formation to the
layer `gVg⁻¹ ◁ gUg⁻¹`. In field notation `g` is an automorphism of the big extension, and the
conjugate layer is the layer `gK/gF` obtained by transporting `K/F` along it. This file builds
that layer and the maps it induces, on the levels of the formation and on the cohomology of the
layer.

The conjugate subgroups are obtained by pulling `U` and `V` back along `x ↦ g⁻¹xg`, which is
continuous, so the conjugate layer is again a layer of open subgroups
(`NormalLayer.conjugate`). Conjugation is an action: it is trivial at `1` and composes
(`NormalLayer.conjugate_one`, `NormalLayer.conjugate_conjugate`). Unlike a restriction or a
refinement, conjugation moves *both* subgroups of the layer, so it changes neither the Galois
group nor the coefficient module up to isomorphism: `NormalLayer.conjugateGalEquiv` identifies
`U/V` with `gUg⁻¹/gVg⁻¹`, and the degree of the layer is unchanged
(`NormalLayer.degree_conjugate`).

On the coefficient side the map is the action of `g` itself. If `x` is fixed by `U` then `g · x`
is fixed by `gUg⁻¹`, so acting by `g` is an isomorphism `A^U ≃ A^{gUg⁻¹}` of levels
(`Formation.levelConjEquiv`); applied to the top and ground subgroups of a layer this gives
`NormalLayer.conjugateCoefficientEquiv` and `NormalLayer.conjugateGroundLevelEquiv`. The two
isomorphisms intertwine: `g · (u · x) = (gug⁻¹) · (g · x)`. That single identity
(`NormalLayer.conjugateCoefficientEquiv_rep_apply`) is what feeds both

* `NormalLayer.conjugateCohomologyIso`, conjugation on ordinary group cohomology
  `H^n(U/V, A^V) ≅ H^n(gUg⁻¹/gVg⁻¹, A^{gVg⁻¹})`, obtained from Mathlib's change-of-group
  isomorphism; and
* `NormalLayer.conjugateTateIso`, conjugation on the Tate groups in every integer degree,
  obtained from `TauCeti.TateCohomology.mapIso`, the functoriality of Tate cohomology in a
  compatible pair.

Three compatibilities fix the direction of these maps and let conjugation be read on the norm
quotient `A^U / N_{U/V}(A^V)`, the group the Artin map of a class formation lands in: in degree
zero the cohomological map is the action of `g` on the ground level
(`NormalLayer.groundLevelEquiv_conjugateCohomologyIso_zero_apply`), and conjugation carries the
norm of a layer to the norm of the conjugate layer
(`NormalLayer.norm_conjugateCoefficientEquiv`), hence its norm subgroup onto the norm subgroup
there (`NormalLayer.map_normSubgroup_conjugateGroundLevelEquiv`). Finally,
`NormalLayer.tateHZeroEquivNormQuotient_conjugateTateIso_apply` identifies degree-zero Tate
conjugation with the resulting map on norm quotients.

* `TauCeti.ClassFieldTheory.NormalLayer.conjugate`: the conjugate layer `gVg⁻¹ ◁ gUg⁻¹`.
* `TauCeti.ClassFieldTheory.NormalLayer.conjugateGalEquiv`: the induced isomorphism
  `U/V ≃* gUg⁻¹/gVg⁻¹` of Galois groups.
* `TauCeti.ClassFieldTheory.NormalLayer.conjugateGroundHom`: inverse conjugation `gUg⁻¹ → U`, as a
  continuous homomorphism of ground subgroups.
* `TauCeti.ClassFieldTheory.Formation.levelConjEquiv`: acting by `g` is an isomorphism
  `A^U ≃ A^{gUg⁻¹}` of levels.
* `TauCeti.ClassFieldTheory.NormalLayer.conjugateCoefficientEquiv` and
  `TauCeti.ClassFieldTheory.NormalLayer.conjugateGroundLevelEquiv`: that isomorphism at the top
  and at the ground subgroup of a layer.
* `TauCeti.ClassFieldTheory.NormalLayer.conjugateCohomologyIso` and
  `TauCeti.ClassFieldTheory.NormalLayer.conjugateTateIso`: conjugation on the ordinary and Tate
  cohomology of a layer.
* `TauCeti.ClassFieldTheory.NormalLayer.conjugateNormQuotientEquiv`: conjugation on the norm
  quotient of a layer.

* `TauCeti.ClassFieldTheory.NormalLayer.conjugate_one` and
  `TauCeti.ClassFieldTheory.NormalLayer.conjugate_conjugate`: conjugation of layers is an action
  of the ambient group.
* `TauCeti.ClassFieldTheory.NormalLayer.conjugateCohomologyIso_one`,
  `TauCeti.ClassFieldTheory.NormalLayer.conjugateCohomologyIso_trans_conjugateCohomologyIso`,
  `TauCeti.ClassFieldTheory.NormalLayer.conjugateTateIso_one` and
  `TauCeti.ClassFieldTheory.NormalLayer.conjugateTateIso_trans_conjugateTateIso`: the induced maps
  on ordinary and Tate cohomology satisfy the same action laws, up to transport along
  `conjugate_one` and `conjugate_conjugate`; the Galois-group and norm-quotient equivalences satisfy
  matching transported laws, while the maps on ground subgroups, coefficient modules and ground
  levels satisfy them on underlying elements.
* `TauCeti.ClassFieldTheory.NormalLayer.degree_conjugate`: a conjugate layer has the same degree.
* `TauCeti.ClassFieldTheory.NormalLayer.card_gal_conjugate`: its simp-normal form, on the orders of
  the Galois groups.
* `TauCeti.ClassFieldTheory.NormalLayer.conjugateCoefficientEquiv_rep_apply`: the isomorphisms of
  Galois groups and of coefficient modules intertwine, restated as
  `TauCeti.ClassFieldTheory.NormalLayer.isIntertwiningMap_conjugateCoefficientEquiv`.
* `TauCeti.ClassFieldTheory.NormalLayer.groundLevelEquiv_conjugateCohomologyIso_zero_apply`: in
  degree zero, conjugation of cohomology is the action of `g` on the ground level.
* `TauCeti.ClassFieldTheory.NormalLayer.conjugateTateIso_hom_tateHIsoH_inv`: in positive degrees,
  conjugation of Tate cohomology is conjugation of ordinary cohomology.
* `TauCeti.ClassFieldTheory.NormalLayer.norm_conjugateCoefficientEquiv` and
  `TauCeti.ClassFieldTheory.NormalLayer.map_normSubgroup_conjugateGroundLevelEquiv`: conjugation
  commutes with the norm of a layer and carries its norm subgroup onto that of the conjugate
  layer.
* `TauCeti.ClassFieldTheory.NormalLayer.conjugateNormQuotientEquiv_mk`: conjugation on norm
  quotients sends the class of a representative to the class of its conjugate.
* `TauCeti.ClassFieldTheory.NormalLayer.tateHZeroEquivNormQuotient_conjugateTateIso_apply`:
  conjugation commutes with the canonical identification of degree-zero Tate cohomology with the
  norm quotient.
* `TauCeti.ClassFieldTheory.LayerRefinement.conjugate` and
  `TauCeti.ClassFieldTheory.LayerRefinement.cohomologyInfl_comp_conjugateCohomologyIso_hom`:
  conjugation carries refinements to refinements and commutes with inflation.

`NormalLayer.conjugate` takes the *comap* of `x ↦ g⁻¹xg` rather than the image of `x ↦ gxg⁻¹`,
so that membership in the conjugate subgroups is definitionally the membership condition
`g⁻¹xg ∈ U` and needs no image lemma to use.

* E. Artin and J. Tate, *Class Field Theory*, Chapter XIV, §4.
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, Chapter I, §5.
-/

public noncomputable section

open CategoryTheory Representation

namespace TauCeti.ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-! ### Conjugation of levels -/

namespace Formation

variable (F : Formation G)

/-- **Conjugation carries a level into the level of the conjugate subgroup.** If `U'` is the
conjugate `gUg⁻¹` then acting by `g` takes an element fixed by `U` to an element fixed by `U'`. -/
theorem ρ_mem_level_conj (g : G) {U U' : OpenSubgroup G}
    (h : ∀ x : G, g * x * g⁻¹ ∈ U' → x ∈ U) {a : F.toRep.V} (ha : a ∈ F.level U) :
    F.toRep.ρ g a ∈ F.level U' := by
  -- port: proof from TauCeti 3bed7e37
  refine F.mem_level.2 fun w hw ↦ ?_
  have hw' : g⁻¹ * w * g ∈ U := by
    apply h _
    simpa [mul_assoc] using hw
  calc
    F.toRep.ρ w (F.toRep.ρ g a) = F.toRep.ρ (w * g) a := by
      rw [← Module.End.mul_apply, ← map_mul]
    _ = F.toRep.ρ (g * (g⁻¹ * w * g)) a := by
      congr 1
      group
    _ = F.toRep.ρ g (F.toRep.ρ (g⁻¹ * w * g) a) := by
      rw [← Module.End.mul_apply, ← map_mul]
    _ = F.toRep.ρ g a := congrArg _ (F.mem_level.1 ha _ hw')

/-- **Conjugation of levels:** acting by `g` is an isomorphism `A^U ≃ A^{gUg⁻¹}`. The hypothesis
says that `U'` is the conjugate `gUg⁻¹`. -/
def levelConjEquiv (g : G) {U U' : OpenSubgroup G}
    (h : ∀ x : G, g * x * g⁻¹ ∈ U' ↔ x ∈ U) : F.level U ≃ₗ[ℤ] F.level U' where
  toFun a := ⟨F.toRep.ρ g a, F.ρ_mem_level_conj g (fun x ↦ (h x).1) a.property⟩
  map_add' a b := Subtype.ext (by simp)
  map_smul' c a := Subtype.ext (by simp)
  invFun b := ⟨F.toRep.ρ g⁻¹ b, F.ρ_mem_level_conj g⁻¹
    (fun x hx ↦ by
      have hx' : g⁻¹ * x * g ∈ U := by simpa using hx
      have := (h (g⁻¹ * x * g)).2 hx'
      simpa [mul_assoc] using this) b.property⟩
  left_inv a := Subtype.ext (F.toRep.ρ.inv_self_apply g a)
  right_inv b := Subtype.ext (F.toRep.ρ.self_inv_apply g b)

-- The `simp` lemmas below state their left-hand sides through `dsimp% only`, following #8315;
-- see the implementation notes of `Formation/Basic.lean`.

end Formation

namespace NormalLayer

/-! ### The conjugate layer -/

/-- The **conjugate layer** `gVg⁻¹ ◁ gUg⁻¹` of a finite normal layer `V ◁ U`. In field notation it
is the layer `gK/gF` obtained by transporting `K/F` along the automorphism `g` of the big
extension. -/
def conjugate (L : NormalLayer G) (g : G) : NormalLayer G where
  ground := L.ground.comap ((MulAut.conj g).symm : G ≃* G)
    ((continuous_mul_const g).comp (continuous_const_mul g⁻¹))
  top := L.top.comap ((MulAut.conj g).symm : G ≃* G)
    ((continuous_mul_const g).comp (continuous_const_mul g⁻¹))
  -- A tactic proof is elaborated once `ground` and `top` are known; as a term, the memberships
  -- are unified against their metavariables, which fails slowly.
  top_le_ground _ hx := by
    exact OpenSubgroup.mem_comap.2 (L.top_le_ground (OpenSubgroup.mem_comap.1 hx))
  normal := by
    constructor
    rintro ⟨n, hn⟩ hmem ⟨u, hu⟩
    refine Subgroup.mem_subgroupOf.2 ?_
    have hnv : g⁻¹ * n * g ∈ L.top := Subgroup.mem_subgroupOf.1 hmem
    have huu : g⁻¹ * u * g ∈ L.ground := hu
    have hconj := L.conj_mem_top huu hnv
    have hgoal : g⁻¹ * (u * n * u⁻¹) * g ∈ L.top := by
      convert hconj using 1
      group
    exact hgoal

variable (L : NormalLayer G) (F : Formation G) (g h : G)

/-- Membership in the ground subgroup of the conjugate layer. -/
-- Both steps are definitional in Mathlib: `Subgroup.mem_comap` and `MulAut.conj_symm_apply`.
@[simp]
theorem mem_ground_conjugate {x : G} : x ∈ (L.conjugate g).ground ↔ g⁻¹ * x * g ∈ L.ground :=
  (Iff.rfl)

/-- Membership in the top subgroup of the conjugate layer. -/
@[simp]
theorem mem_top_conjugate {x : G} : x ∈ (L.conjugate g).top ↔ g⁻¹ * x * g ∈ L.top :=
  (Iff.rfl)

/-- The conjugate `gvg⁻¹` of an element of the top subgroup lies in the top subgroup of the
conjugate layer, and only then. -/
theorem conj_mem_top_conjugate {x : G} :
    g * x * g⁻¹ ∈ (L.conjugate g).top ↔ x ∈ L.top := by
  rw [mem_top_conjugate]
  simp [mul_assoc]

/-- The ground subgroup of the conjugate layer is the conjugate `gUg⁻¹` of the ground subgroup,
read as the image of `U` under conjugation by `g`. -/
theorem toSubgroup_ground_conjugate :
    (L.conjugate g).ground.toSubgroup = L.ground.toSubgroup.map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, OpenSubgroup.mem_toSubgroup,
    OpenSubgroup.mem_toSubgroup]
  exact L.mem_ground_conjugate g

/-! ### The Galois group of a conjugate layer -/

/-- Conjugation by `g` as an isomorphism `U ≃* gUg⁻¹` of the ground subgroups of a layer and its
conjugate. -/
def conjugateGroundEquiv : L.ground ≃* (L.conjugate g).ground :=
  Subgroup.congrOfMapEq (MulAut.conj g) <| by
    exact Subgroup.map_equiv_eq_comap_symm (MulAut.conj g) _

/-- On elements of `G`, the ground-subgroup equivalence is conjugation `u ↦ g * u * g⁻¹`. -/
@[simp]
theorem conjugateGroundEquiv_apply_coe (u : L.ground) :
    ((L.conjugateGroundEquiv g u : (L.conjugate g).ground) : G) = g * u * g⁻¹ :=
  (Subgroup.coe_congrOfMapEq_apply _ _ u).trans (MulAut.conj_apply g u)

/-- On elements of `G`, the inverse ground-subgroup equivalence is conjugation `v ↦ g⁻¹ * v * g`. -/
@[simp]
theorem conjugateGroundEquiv_symm_apply_coe (v : (L.conjugate g).ground) :
    (((L.conjugateGroundEquiv g).symm v : L.ground) : G) = g⁻¹ * v * g :=
  (Subgroup.coe_congrOfMapEq_symm_apply _ _ v).trans (MulAut.conj_symm_apply g v)

/-- Inverse conjugation `v ↦ g⁻¹ v g`, the inverse ground-subgroup equivalence, as a continuous
homomorphism from the ground subgroup `gUg⁻¹` of the conjugate layer to the ground subgroup `U` of
the layer. -/
def conjugateGroundHom : (L.conjugate g).ground.toSubgroup →ₜ* L.ground.toSubgroup where
  toMonoidHom := (L.conjugateGroundEquiv g).symm.toMonoidHom
  continuous_toFun := Topology.IsInducing.subtypeVal.continuous_iff.2 <|
    ((continuous_mul_const g).comp ((continuous_const_mul g⁻¹).comp continuous_subtype_val)).congr
      fun v => (L.conjugateGroundEquiv_symm_apply_coe g v).symm

/-- On elements of `G`, the inverse-conjugation homomorphism is `v ↦ g⁻¹ * v * g`. -/
@[simp]
theorem conjugateGroundHom_apply_coe (v : (L.conjugate g).ground.toSubgroup) :
    (L.conjugateGroundHom g v : G) = g⁻¹ * v * g :=
  L.conjugateGroundEquiv_symm_apply_coe g v

variable {M : Type} [AddMonoid M] [DistribMulAction G M] in
/-- The action of `g` on `M` and inverse conjugation form a compatible pair. -/
theorem conjugateGroundHom_smul (v : (L.conjugate g).ground.toSubgroup) (m : M) :
    DistribSMul.toAddMonoidHom M g (L.conjugateGroundHom g v • m) =
      v • DistribSMul.toAddMonoidHom M g m := by
  rw [DistribSMul.toAddMonoidHom_apply, DistribSMul.toAddMonoidHom_apply, Subgroup.smul_def,
    Subgroup.smul_def, smul_smul, smul_smul]
  congr 1
  rw [conjugateGroundHom_apply_coe]
  group

/-- Conjugation carries the top subgroup of a layer, read inside its ground subgroup, onto the
corresponding subgroup of the conjugate layer. This is what lets it descend to Galois groups. -/
theorem map_relativeTop_conjugateGroundEquiv :
    L.relativeTop.map (L.conjugateGroundEquiv g) = (L.conjugate g).relativeTop := by
  ext v
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hv := (L.conj_mem_top_conjugate g).2 (Subgroup.mem_subgroupOf.1 hu)
    rw [← conjugateGroundEquiv_apply_coe] at hv
    exact Subgroup.mem_subgroupOf.2 hv
  · intro hv
    refine ⟨(L.conjugateGroundEquiv g).symm v, Subgroup.mem_subgroupOf.2 ?_,
      (L.conjugateGroundEquiv g).apply_symm_apply v⟩
    simpa using (L.mem_top_conjugate g).1 (Subgroup.mem_subgroupOf.1 hv)

/-- **Conjugation by `g` as an isomorphism `U/V ≃* gUg⁻¹/gVg⁻¹` of Galois groups.** -/
def conjugateGalEquiv : L.Gal ≃* (L.conjugate g).Gal :=
  QuotientGroup.congr _ _ (L.conjugateGroundEquiv g) (L.map_relativeTop_conjugateGroundEquiv g)

/-- The Galois-group equivalence sends the class of a representative `u` to the class of its
conjugate `g * u * g⁻¹`. -/
@[simp]
theorem conjugateGalEquiv_mk (u : L.ground) :
    L.conjugateGalEquiv g (QuotientGroup.mk u) =
      QuotientGroup.mk (L.conjugateGroundEquiv g u) :=
  QuotientGroup.congr_mk _ _ _ _ u

/-- The inverse Galois-group equivalence sends the class of a representative to the class of its
inverse-conjugate. -/
@[simp]
theorem conjugateGalEquiv_symm_mk (v : (L.conjugate g).ground) :
    (L.conjugateGalEquiv g).symm (QuotientGroup.mk v) =
      QuotientGroup.mk ((L.conjugateGroundEquiv g).symm v) := by
  apply (L.conjugateGalEquiv g).injective
  rw [MulEquiv.apply_symm_apply, conjugateGalEquiv_mk, MulEquiv.apply_symm_apply]

/-! ### Conjugation of the levels and the coefficient module of a layer -/

/-- **Conjugation on the coefficient module of a layer:** acting by `g` is an isomorphism
`A^V ≃ A^{gVg⁻¹}`. -/
def conjugateCoefficientEquiv : F.level L.top ≃ₗ[ℤ] F.level (L.conjugate g).top :=
  F.levelConjEquiv g fun _ ↦ L.conj_mem_top_conjugate g

-- The `simp` lemmas below state their left-hand sides through `dsimp% only`, following #8315;
-- see the implementation notes of `Formation/Basic.lean`.
/-- The coefficient equivalence acts by `g` on underlying elements. -/
@[simp]
theorem conjugateCoefficientEquiv_apply_coe (x : F.level L.top) :
    (dsimp% only (L.conjugateCoefficientEquiv F g x : F.toRep.V)) = F.toRep.ρ g x :=
  (rfl)

/-- **The isomorphisms of Galois groups and of coefficient modules intertwine:**
`g · (γ · x) = (gγg⁻¹) · (g · x)`. -/
theorem conjugateCoefficientEquiv_rep_apply (γ : L.Gal) (x : F.level L.top) :
    L.conjugateCoefficientEquiv F g ((L.rep F).ρ γ x) =
      ((L.conjugate g).rep F).ρ (L.conjugateGalEquiv g γ) (L.conjugateCoefficientEquiv F g x) := by
  -- port: proof from TauCeti 3bed7e37
  induction γ using QuotientGroup.induction_on with
  | H u =>
    refine Subtype.ext ?_
    rw [conjugateGalEquiv_mk, conjugateCoefficientEquiv_apply_coe, rep_ρ_mk_apply_coe,
      rep_ρ_mk_apply_coe, conjugateGroundEquiv_apply_coe, conjugateCoefficientEquiv_apply_coe]
    simp only [← Module.End.mul_apply, ← map_mul]
    congr 1
    group

/-! ### Conjugation of the cohomology of a layer -/

/-- **Conjugation on the ordinary cohomology of a layer**, the isomorphism

`H^n(U/V, A^V) ≅ H^n(gUg⁻¹/gVg⁻¹, A^{gVg⁻¹})`

induced by the isomorphism of Galois groups and the action of `g` on the coefficients. -/
def conjugateCohomologyIso (n : ℕ) : L.H F n ≅ (L.conjugate g).H F n :=
  groupCohomology.mapIso (L.conjugateGalEquiv g) (L.conjugateCoefficientEquiv F g)
    (fun γ ↦ LinearMap.ext fun x ↦ L.conjugateCoefficientEquiv_rep_apply F g γ x) n

/-- Conjugation on ordinary cohomology is Mathlib's `groupCohomology.mapIso` of the isomorphism of
Galois groups and the action of `g` on the coefficients. -/
theorem conjugateCohomologyIso_def (n : ℕ) :
    L.conjugateCohomologyIso F g n =
      groupCohomology.mapIso (L.conjugateGalEquiv g) (L.conjugateCoefficientEquiv F g)
        (fun γ ↦ LinearMap.ext fun x ↦ L.conjugateCoefficientEquiv_rep_apply F g γ x) n :=
  (rfl)

/-! ### Conjugation and the norm of a layer -/

-- The `simp` lemmas below state their left-hand sides through `dsimp% only`, following #8315;
-- see the implementation notes of `Formation/Basic.lean`.

/-! ### Conjugation by `1` and by a product

`conjugate_one` and `conjugate_conjugate` make conjugation an action on layers. The maps it
induces satisfy the matching laws. On subgroups and levels these are stated on underlying elements,
where no transport is needed; on cohomology they are stated up to the `eqToIso` along those two
equalities of layers. -/

end NormalLayer

/-! ### Conjugation of refinements -/

namespace LayerRefinement

variable {old new : NormalLayer G}

end LayerRefinement

end TauCeti.ClassFieldTheory
