/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Norm
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.GroundNorm
public import Mathlib.GroupTheory.Abelianization.Finite
public import Mathlib.Order.Closure
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.GroupTheory.QuotientGroup.ThirdIso
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Restriction
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.ArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Refinement
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Units
public import TauCeti.RingTheory.Norm.Units
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Let `L/K` be a finite Galois extension. Every `K`-embedding `ι : L →ₐ[K] Kˢ` into the separable
closure has the same image, so the subgroup of `G_K = Gal(Kˢ/K)` fixing it does not depend on
`ι`: it is the open normal subgroup `TauCeti.fixingOpenNormalSubgroup K L`, the fixing subgroup of
the normal closure of `L` in `Kˢ`, equal to `TauCeti.galoisOpenNormalSubgroup K L ι` for every
`ι`.
Its layer `V ◁ G_K` in the formation `unitsFormation K` of `(Kˢ)ˣ` is the abstract counterpart of
`L/K`, and this file identifies its two ends with the concrete objects of finite class field
theory:

* the Galois group `G_K ⧸ V` of the layer is `Gal(L/K)` (`layerGalEquiv ι`), through restriction
  along `ι` (`TauCeti.quotientFixingSubgroupFieldRangeEquiv`); another embedding changes this
  identification by an inner automorphism of `Gal(L/K)` (`layerGalEquiv_comp`), so its
  abelianization does not depend on `ι` (`abelianizationCongr_layerGalEquiv`);
* the ground and top levels of the layer are `Kˣ` and `Lˣ`
  (`TauCeti.ClassFieldTheory.unitsLevelEquiv`), the norm of the
  layer is the field norm `N_{L/K}` (`norm_unitsLevelEquiv`), and so the norm quotient of the layer
  is `Kˣ / N_{L/K}(Lˣ)` (`layerNormQuotientEquiv`);
* the layer cohomology is ordinary Galois cohomology of `L/K` with coefficients in `Lˣ`
  (`layerCohomologyEquiv`).

These are the two identifications through which the abstract Artin map of a class formation on
`unitsFormation K` becomes the norm-residue map `Kˣ / N_{L/K}(Lˣ) ≃ Gal(L/K)^ab` of finite local
reciprocity. Nothing here uses that `K` is local.

The norm computation is done more generally, for the level of an arbitrary finite subextension
`ι : E →ₐ[K] Kˢ`, with no normality assumption: the norm `Formation.levelNorm` from that level to
the level of `G_K` is the field norm `N_{E/K}` (`levelNorm_unitsLevelEquiv`). The norm of the layer
of `L` is the field norm `N_{L/K}` (`norm_unitsLevelEquiv`), the case `E = L`, because the norm of
a layer is `Formation.levelNorm` between its top and ground levels
(`TauCeti.ClassFieldTheory.NormalLayer.toAddMonoidHom_norm`). The non-normal case is needed for
the norm functoriality of the absolute local Artin map, where the ground level of a restricted
layer is cut out by a subextension that need not be normal.

* `TauCeti.ClassFieldTheory.layerGalEquiv ι`: the Galois group of the layer is `Gal(L/K)`.
* `TauCeti.ClassFieldTheory.layerNormQuotientEquiv K L`: the norm quotient of the layer is
  `Kˣ / N_{L/K}(Lˣ)`.
* `TauCeti.ClassFieldTheory.layerCohomologyEquiv ι`: the cohomology of the layer is the concrete
  Galois cohomology of `L/K` with coefficients in `Lˣ`.

* `TauCeti.ClassFieldTheory.fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup`: the top
  level of the layer is cut out by the image of any embedding of `L`, so that
  `TauCeti.ClassFieldTheory.unitsLevelEquiv` identifies it with `Lˣ`.
* `TauCeti.ClassFieldTheory.eq_top_of_fixedField_toSubgroup_eq`: the only open subgroup of `G_K`
  with fixed field `K` is `G_K`.
* `TauCeti.ClassFieldTheory.abelianizationCongr_layerGalEquiv`: the identification of the
  abelianized Galois group does not depend on the embedding.
* `TauCeti.ClassFieldTheory.levelNorm_unitsLevelEquiv`: for a finite extension `E/K` embedded in
  `Kˢ`, not necessarily normal, the norm `Formation.levelNorm` from the level of `Gal(Kˢ/E)` to the
  level of `G_K` is the field norm `N_{E/K}`.
* `TauCeti.ClassFieldTheory.norm_unitsLevelEquiv`: in particular, the norm of the layer of `L` is
  the field norm `N_{L/K}`.
* `TauCeti.ClassFieldTheory.unitsLevelEquiv_mem_normSubgroup_iff`: an element of `Kˣ` lies in
  the norm subgroup of the layer exactly when it is a field norm from `L`.

* E. Artin and J. Tate, *Class Field Theory*, Chapter XIV, §1.
* J.-P. Serre, *Local Fields*, Chapter XI, §3.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open IntermediateField

variable {K : Type} [Field K]

/-! ### The ground and top levels of the layer -/

section Level

variable (K) in
/-- The fixed field of the whole group `G_K` is `K`, the image of the structure map
`K →ₐ[K] Kˢ`. This is the hypothesis under which `unitsLevelEquiv` identifies the level
`((Kˢ)ˣ)^{G_K}` with `Kˣ`. -/
theorem fixedField_toSubgroup_top_eq_fieldRange :
    fixedField (⊤ : OpenSubgroup (AbsoluteGaloisGroup K)).toSubgroup =
      (Algebra.ofId K (SeparableClosure K)).fieldRange := by
  rw [TauCeti.fixedField_toSubgroup_top]
  ext x
  simp [mem_bot, Algebra.ofId_apply]

/-- The only open subgroup of `G_K` whose fixed field is `K` is `G_K` itself. -/
theorem eq_top_of_fixedField_toSubgroup_eq {W : OpenSubgroup (AbsoluteGaloisGroup K)}
    (h : fixedField W.toSubgroup = (Algebra.ofId K (SeparableClosure K)).fieldRange) : W = ⊤ :=
  OpenSubgroup.toSubgroup_injective <|
    (toSubgroup_eq_fixingSubgroup_of_fixedField_eq
      (h.trans (fixedField_toSubgroup_top_eq_fieldRange K).symm)).trans
      (toSubgroup_eq_fixingSubgroup_of_fixedField_eq rfl).symm

variable (K) in
/-- The fixed field of the ground subgroup `G_K` of a layer `V ◁ G_K` is `K`, the image of the
structure map `K →ₐ[K] Kˢ`. This is the hypothesis under which `unitsLevelEquiv` identifies the
ground level of such a layer with `Kˣ`. -/
theorem fixedField_ground_ofOpenNormal (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) :
    fixedField (NormalLayer.ofOpenNormal V).ground.toSubgroup =
      (Algebra.ofId K (SeparableClosure K)).fieldRange := by
  rw [NormalLayer.ground_ofOpenNormal, fixedField_toSubgroup_top_eq_fieldRange]

variable {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- The fixed field of the top subgroup of the layer of a finite Galois extension `L/K` is the
image of `L` under any `K`-embedding `ι`. This is the hypothesis under which `unitsLevelEquiv`
identifies the top level of the layer with `Lˣ`. -/
theorem fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup (ι : L →ₐ[K] SeparableClosure K) :
    fixedField (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).top.toSubgroup =
      ι.fieldRange := by
  rw [NormalLayer.top_ofOpenNormal,
    fixingOpenNormalSubgroup_toSubgroup ι, InfiniteGalois.fixedField_fixingSubgroup]

end Level

/-! ### The Galois group of the layer -/

section Galois

variable {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- **The Galois group of the layer of a finite Galois extension `L/K` is `Gal(L/K)`**: the class
of `σ ∈ G_K` in `G_K ⧸ V`, for `V = fixingOpenNormalSubgroup K L`, is sent to the restriction
`ι.restrictNormalHom σ` of `σ` along the embedding `ι` (`layerGalEquiv_mk`). It is
`TauCeti.quotientFixingSubgroupFieldRangeEquiv K L ι` read on the layer. Another embedding changes
this identification by an inner automorphism (`layerGalEquiv_comp`). -/
def layerGalEquiv (ι : L →ₐ[K] SeparableClosure K) :
    (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).Gal ≃* Gal(L/K) :=
  (NormalLayer.galOfOpenNormalEquiv _).trans <|
    (QuotientGroup.quotientMulEquivOfEq (fixingOpenNormalSubgroup_toSubgroup ι)).trans
      (quotientFixingSubgroupFieldRangeEquiv K L ι)

/-- `layerGalEquiv ι` sends the class of `σ ∈ G_K` to the restriction of `σ` along `ι`. -/
@[simp]
theorem layerGalEquiv_mk (ι : L →ₐ[K] SeparableClosure K)
    (σ : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).ground) :
    layerGalEquiv ι (σ : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).Gal) =
      ι.restrictNormalHom (σ : AbsoluteGaloisGroup K) := by
  rw [layerGalEquiv, MulEquiv.trans_apply, NormalLayer.galOfOpenNormalEquiv_mk,
    MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk,
    quotientFixingSubgroupFieldRangeEquiv_mk]

/-- Read on the image of `ι` through `ι.equivFieldRange`, `layerGalEquiv ι` sends the class of
`u` to the restriction of `u` to the image: its value at `x` is `u x`. -/
theorem coe_autCongr_layerGalEquiv_mk_apply (ι : L →ₐ[K] SeparableClosure K)
    (u : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).ground) (x : ι.fieldRange) :
    ((ι.equivFieldRange.autCongr
        (layerGalEquiv ι (u : (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).Gal)) x :
          ι.fieldRange) : SeparableClosure K) = (u : AbsoluteGaloisGroup K) x := by
  obtain ⟨y, rfl⟩ := ι.equivFieldRange.surjective x
  simp [AlgEquiv.autCongr_apply]

end Galois

/-! ### The norm from the level of a finite extension -/

section LevelNorm

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

variable {E : Type*} [Field E] [Algebra K E]

/-- **The norm from the level of a finite extension is the field norm**: if the fixed field of the
open subgroup `W` is the image of a `K`-embedding `ι : E →ₐ[K] Kˢ` of an extension `E/K` (finite,
as it is isomorphic to that fixed field), and that of `W₀ ⊇ W` is `K`, then under the
identifications `unitsLevelEquiv` of the two levels with `Eˣ` and `Kˣ`, the norm
`Formation.levelNorm` from `((Kˢ)ˣ)^W` to `((Kˢ)ˣ)^{W₀}` is `N_{E/K}`. The extension `E/K` need
not be normal. -/
theorem levelNorm_unitsLevelEquiv (ι : E →ₐ[K] SeparableClosure K)
    {W W₀ : OpenSubgroup (AbsoluteGaloisGroup K)} (h : W ≤ W₀)
    (hW : fixedField W.toSubgroup = ι.fieldRange)
    (hW₀ : fixedField W₀.toSubgroup = (Algebra.ofId K (SeparableClosure K)).fieldRange)
    (y : Additive Eˣ) :
    (unitsFormation K).levelNorm h (unitsLevelEquiv ι hW y) =
      unitsLevelEquiv (Algebra.ofId K (SeparableClosure K)) hW₀
        (Additive.ofMul (Algebra.normUnits K y.toMul)) := by
  obtain rfl : W₀ = ⊤ := eq_top_of_fixedField_toSubgroup_eq hW₀
  -- `E` is finite over `K`: it is isomorphic to the fixed field of the open subgroup `W`.
  have hfin : FiniteDimensional K ι.fieldRange := hW ▸ finiteDimensional_fixedField_toSubgroup W
  have : FiniteDimensional K E :=
    have : Module.Finite K ι.range := hfin
    Module.Finite.equiv (AlgEquiv.ofInjectiveField ι).symm.toLinearEquiv
  -- The representatives of the cosets of `W` in `G_K` are a transversal of `Gal(Kˢ/ι(E))`, so the
  -- norm is the product of the conjugates of `ι y` (`TauCeti.algebraMap_norm_eq_prod_transversal`).
  have hfix := toSubgroup_eq_fixingSubgroup_of_fixedField_eq hW
  let e := Subgroup.quotientEquivOfEq hfix
  refine Subtype.ext ?_
  rw [Formation.levelNorm_top_apply_coe, unitsLevelEquiv_apply_coe, unitsLevelEquiv_apply_coe,
    finsum_eq_sum_of_fintype]
  calc _ = ∑ q : AbsoluteGaloisGroup K ⧸ W.toSubgroup,
        unitsCoeffEquivUnitsFormation K ((q.out : AbsoluteGaloisGroup K) •
          Additive.ofMul (Units.map (ι : E →* SeparableClosure K) y.toMul)) :=
      Finset.sum_congr rfl fun q _ => (unitsCoeffEquivUnitsFormation_smul K _ _).symm
    _ = _ := by
      rw [← map_sum]
      congr 1
      refine Additive.toMul.injective (Units.ext ?_)
      simp only [toMul_sum, Units.coe_prod, Additive.toMul_smul, toMul_ofMul,
        AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_coe, Algebra.coe_normUnits,
        Algebra.ofId_apply]
      rw [algebraMap_norm_eq_prod_transversal K E ι (fun u => (e.symm u).out) (fun u => by
        rw [← Subgroup.quotientEquivOfEq_mk hfix, QuotientGroup.out_eq', Equiv.apply_symm_apply]),
        ← e.symm.prod_comp]

end LevelNorm

/-! ### The norm quotient of the layer -/

section Norm

variable {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- **The norm of the layer is the field norm**: under the identifications of its top and ground
levels with `Lˣ` and `Kˣ`, the norm `N_{G_K/V}` of the layer of `L` is `N_{L/K}`. This is the
case `E = L` of `levelNorm_unitsLevelEquiv`, since the norm of a layer is `Formation.levelNorm`
between its top and ground levels (`NormalLayer.toAddMonoidHom_norm`). -/
theorem norm_unitsLevelEquiv (ι : L →ₐ[K] SeparableClosure K) (y : Additive Lˣ) :
    (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).norm (unitsFormation K)
        (unitsLevelEquiv ι (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι) y) =
      unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
        (fixedField_ground_ofOpenNormal K (fixingOpenNormalSubgroup K L))
        (Additive.ofMul (Algebra.normUnits K y.toMul)) := by
  rw [← LinearMap.toAddMonoidHom_coe, NormalLayer.toAddMonoidHom_norm]
  exact levelNorm_unitsLevelEquiv ι _ _ _ y

variable (K L) in
/-- **The norm subgroup of the layer is the norm group** `N_{L/K}(Lˣ)`: an element of `Kˣ` lies
in the norm subgroup of the layer of `L` exactly when it is the field norm of a unit of `L`. -/
theorem unitsLevelEquiv_mem_normSubgroup_iff (a : Kˣ) :
    unitsLevelEquiv (Algebra.ofId K (SeparableClosure K))
        (fixedField_ground_ofOpenNormal K (fixingOpenNormalSubgroup K L)) (Additive.ofMul a) ∈
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).normSubgroup (unitsFormation K) ↔
      a ∈ normGroup K L := by
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  rw [NormalLayer.mem_normSubgroup, mem_normGroup_iff,
    (unitsLevelEquiv ι (fixedField_top_ofOpenNormal_fixingOpenNormalSubgroup ι)).surjective.exists]
  constructor
  · rintro ⟨y, hy⟩
    rw [norm_unitsLevelEquiv, EmbeddingLike.apply_eq_iff_eq] at hy
    exact ⟨y.toMul, by rw [← Algebra.coe_normUnits, Additive.ofMul.injective hy]⟩
  · rintro ⟨y, hy⟩
    refine ⟨Additive.ofMul y, ?_⟩
    rw [norm_unitsLevelEquiv, EmbeddingLike.apply_eq_iff_eq]
    exact congrArg Additive.ofMul (Units.ext (by rw [Algebra.coe_normUnits]; exact hy))

variable (K L) in
/-- **The norm quotient of the layer of `L` is `Kˣ / N_{L/K}(Lˣ)`**: the identification
`unitsLevelEquiv` of the ground level of the layer with `Kˣ` descends to the quotients by
`N_{L/K}(Lˣ)` and by the norm subgroup of the layer (`unitsLevelEquiv_mem_normSubgroup_iff`). -/
def layerNormQuotientEquiv :
    Additive (Kˣ ⧸ normGroup K L) ≃+
      (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L)).NormQuotient (unitsFormation K) :=
  NormalLayer.normQuotientEquivOfGroundEquiv _ _ _ (unitsLevelEquiv_mem_normSubgroup_iff K L)

end Norm

/-! ### Cohomology -/

section Cohomology

variable {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

end Cohomology

end TauCeti.ClassFieldTheory
