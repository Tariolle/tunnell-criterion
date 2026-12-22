/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.KrullTopology
import TauCeti.GroupTheory.Index.Basic
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Mathlib's `AlgEquiv.restrictNormalHom` restricts automorphisms of `K/F` to a normal subextension
`M/F` given by a scalar tower `F → M → K`. This file restricts along an arbitrary embedding
`f : M →ₐ[F] K` instead, which is convenient when `M` is an intermediate field sitting inside `K`
through a map other than the algebra map (for example an `IntermediateField.inclusion`).

In an abstract scalar tower with a normal intermediate field, restriction to the intermediate
field is the identity precisely when the automorphism fixes it pointwise; its kernel is the image
of restriction of scalars. For any scalar tower `M/L/K`, `TauCeti.embeddingSubgroup K L M` packages
the subgroup of `Gal(M/K)` fixing the image of `L`, together with its Galois-correspondence,
restriction, and conjugation transport properties.

* `AlgHom.restrictNormalHom`: restriction `Gal(K/F) →* Gal(M/F)` along `f : M →ₐ[F] K`.
* `AlgHom.restrictNormalHom_eq_iff`: `f.restrictNormalHom σ` is the unique automorphism of `M`
  intertwined with `σ` by `f`.
* `AlgHom.restrictNormalHom_toAlgHom`: for the algebra map of a scalar tower this is
  `AlgEquiv.restrictNormalHom`.
* `IntermediateField.restrictNormalHom_val`: for the inclusion of an intermediate field this is
  `AlgEquiv.restrictNormalHom`.
* `IntermediateField.units_map_val_restrictNormalHom`: the inclusion of units of a normal
  intermediate field intertwines restriction with the action on units.
* `AlgHom.restrictNormalHom_comp`: precomposing the embedding with an automorphism conjugates
  restriction.
* `AlgHom.restrictNormalHom_restrictNormalHom`: restriction along a composite of embeddings is
  the composite of the restrictions.
* `IntermediateField.restrictNormalHom_inclusion`: restricting through a larger normal
  intermediate field agrees with direct restriction.
* `IntermediateField.normalClosure_eq_fieldRange` and `AlgHom.exists_comp_eq_of_normal`: the
  embeddings of a normal extension all have the same image and differ by automorphisms.
* `AlgHom.restrictNormalHom_surjective` and `AlgHom.ker_restrictNormalHom`: for a normal `K/F`
  restriction is surjective, and its kernel is the subgroup fixing the image of `f`.
* `IntermediateField.fixingSubgroup_normal`: the fixing subgroup of a normal intermediate field is
  a normal subgroup.
* `AlgHom.normal_fieldRange`: the image of a normal extension is normal.
* `AlgHom.restrictNormalHomOfLE`: in the other direction, restriction `Gal(M/F) →* Gal(N/F)` to a
  normal intermediate field `N` of `K` lying in the image of `f`, with
  `AlgHom.coe_restrictNormalHomOfLE_apply` and `AlgHom.restrictNormalHomOfLE_surjective`.
* `TauCeti.embeddingSubgroup`: the subgroup `Gal(M/L) ≤ Gal(M/K)` fixing the image of `L` in `M`,
  with `TauCeti.range_restrictScalarsHom_eq_embeddingSubgroup`,
  `TauCeti.embeddingSubgroup_normal`, `TauCeti.algEquivEquivEmbeddingSubgroup`,
  `TauCeti.equivFixedFieldEmbeddingSubgroup`, `TauCeti.coe_equivFixedFieldEmbeddingSubgroup_apply`,
  `TauCeti.autCongr_equivFixedFieldEmbeddingSubgroup_comp_restrictNormalHom`,
  `TauCeti.embeddingSubgroup_intermediateField`, `TauCeti.fixedField_embeddingSubgroup`,
  `TauCeti.natCard_embeddingSubgroup`, `TauCeti.index_embeddingSubgroup`,
  `TauCeti.comap_restrictNormalHom_embeddingSubgroup`, and
  `TauCeti.map_autCongr_embeddingSubgroup`.
* `AlgEquiv.restrictNormal_eq_one_iff_algebraMap`: restriction is trivial precisely when the
  automorphism fixes the intermediate field pointwise.
* `AlgEquiv.mem_range_restrictScalarsHom_iff_restrictNormal_eq_one` and
  `AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom`: the restriction kernel is
  the image of restriction of scalars.
* `AlgEquiv.index_range_restrictScalarsHom`: in a finite Galois tower `K ⊆ L ⊆ M`, the image of
  `Gal(M/L)` in `Gal(M/K)` has index `[L : K]`.
* `AlgEquiv.restrictNormal_mul_restrictScalars`: multiplying by an automorphism of the top field
  over the intermediate one does not change the restriction.
* `AlgEquiv.restrictNormalHom_of_compatible`: a compatible pair of maps between normal
  intermediate fields of `Ω/K` carries restriction to the larger field to restriction to the
  smaller field.
* `AlgEquiv.restrictNormalHom_adjoin_simple_eq_one_iff`: restriction to a normal simple
  subextension `F⟮α⟯` is trivial precisely when the automorphism fixes `α`.
* `IntermediateField.subsingleton_algEquiv_of_eq_bot`: an intermediate field equal to the base
  field has only the trivial automorphism.
-/

public section

namespace TauCeti

section RestrictAlong

variable {F K M : Type*} [Field F] [Field K] [Field M] [Algebra F K] [Algebra F M]

/-- The image of a normal extension `M/F` under an `F`-embedding is normal over `F`. -/
instance _root_.AlgHom.normal_fieldRange (f : M →ₐ[F] K) [Normal F M] : Normal F f.fieldRange :=
  Normal.of_algEquiv f.equivFieldRange

/-- Restriction of automorphisms along an embedding `f : M →ₐ[F] K` of a normal extension `M/F`.
Every `σ : Gal(K/F)` maps the image of `f` to itself, and `f.restrictNormalHom σ` is the
automorphism of `M` it induces, so that `f (f.restrictNormalHom σ x) = σ (f x)`
(`AlgHom.restrictNormalHom_commutes`). For the algebra map of a scalar tower this is
`AlgEquiv.restrictNormalHom` (`AlgHom.restrictNormalHom_toAlgHom`). -/
noncomputable def _root_.AlgHom.restrictNormalHom (f : M →ₐ[F] K) [Normal F M] :
    Gal(K/F) →* Gal(M/F) :=
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower F M K := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  AlgEquiv.restrictNormalHom M

@[simp]
theorem _root_.AlgHom.restrictNormalHom_commutes (f : M →ₐ[F] K) [Normal F M] (σ : Gal(K/F))
    (x : M) : f (f.restrictNormalHom σ x) = σ (f x) :=
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower F M K := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  AlgEquiv.restrictNormal_commutes σ M x

/-- `f.restrictNormalHom σ` is the unique automorphism of `M` intertwined with `σ` by `f`. -/
theorem _root_.AlgHom.restrictNormalHom_eq_iff (f : M →ₐ[F] K) [Normal F M] {σ : Gal(K/F)}
    {τ : Gal(M/F)} : f.restrictNormalHom σ = τ ↔ ∀ x, σ (f x) = f (τ x) := by
  refine ⟨fun h x ↦ by rw [← h, AlgHom.restrictNormalHom_commutes], fun h ↦ ?_⟩
  ext x
  exact f.injective ((f.restrictNormalHom_commutes σ x).trans (h x))

/-- For a normal `K/F`, every automorphism of `M/F` is the restriction of one of `K/F`. -/
theorem _root_.AlgHom.restrictNormalHom_surjective (f : M →ₐ[F] K) [Normal F M] [Normal F K] :
    Function.Surjective f.restrictNormalHom :=
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower F M K := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  AlgEquiv.restrictNormalHom_surjective K

/-- **The fixing subgroup of a normal intermediate field is normal**, being the kernel of
restriction. Neither separability nor normality of the ambient extension `K/F` is used. -/
instance _root_.IntermediateField.fixingSubgroup_normal (L : IntermediateField F K) [Normal F L] :
    L.fixingSubgroup.Normal :=
  L.restrictNormalHom_ker (K := F) (L := K) ▸ (AlgEquiv.restrictNormalHom L).normal_ker

/-- **Restriction along a twisted embedding is conjugate**: precomposing `f` with an automorphism
`τ` of `M/F` conjugates restriction along `f` by `τ`. -/
theorem _root_.AlgHom.restrictNormalHom_comp (f : M →ₐ[F] K) [Normal F M] (τ : Gal(M/F))
    (σ : Gal(K/F)) :
    (f.comp (τ : M →ₐ[F] M)).restrictNormalHom σ = τ⁻¹ * f.restrictNormalHom σ * τ := by
  rw [AlgHom.restrictNormalHom_eq_iff]
  intro x
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgHom.comp_apply,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
    AlgHom.restrictNormalHom_commutes]

/-- **The normal closure of a normal extension is its image**: every `F`-embedding of a normal
extension `M/F` into `K` has image the normal closure of `M` in `K`, so all of them have the
same image. -/
theorem _root_.IntermediateField.normalClosure_eq_fieldRange (f : M →ₐ[F] K)
    [Normal F M] : IntermediateField.normalClosure F M K = f.fieldRange := by
  refine le_antisymm (iSup_le fun g y hy ↦ ?_) f.fieldRange_le_normalClosure
  -- `g` factors through the image of `f`, whose `F`-embeddings into `K` all have that image.
  obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
  rw [← (g.comp f.equivFieldRange.symm.toAlgHom).fieldRange_of_normal]
  exact ⟨f.equivFieldRange x, by simp⟩

/-- **Two embeddings of a normal extension differ by an automorphism**: for `F`-embeddings
`f g : M →ₐ[F] K` of a normal extension `M/F`, there is `τ ∈ Gal(M/F)` with `g = f ∘ τ`. -/
theorem _root_.AlgHom.exists_comp_eq_of_normal (f g : M →ₐ[F] K) [Normal F M] :
    ∃ τ : Gal(M/F), f.comp (τ : M →ₐ[F] M) = g := by
  have h : g.fieldRange = f.fieldRange := by
    rw [← IntermediateField.normalClosure_eq_fieldRange,
      ← IntermediateField.normalClosure_eq_fieldRange]
  refine ⟨g.equivFieldRange.trans
    ((IntermediateField.equivOfEq h).trans f.equivFieldRange.symm), ?_⟩
  ext x
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    ← AlgHom.equivFieldRange_apply_coe, AlgEquiv.apply_symm_apply,
    IntermediateField.equivOfEq_apply, AlgHom.equivFieldRange_apply_coe]

end RestrictAlong

/-! ### The fixing subgroup of an intermediate extension -/

section EmbeddingSubgroup

variable (K L M : Type*) [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

/-- Restriction as a group homomorphism agrees with restriction of an automorphism. -/
theorem _root_.AlgEquiv.restrictNormalHom_apply_eq_restrictNormal [Normal K L] (σ : M ≃ₐ[K] M) :
    (AlgEquiv.restrictNormalHom L) σ = σ.restrictNormal L :=
  rfl

end EmbeddingSubgroup

end TauCeti

/-! ### Restriction along compatible normal subextensions -/

section CompatibleRestriction

open IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
  {E M : IntermediateField K Ω} [Normal K E] [Normal K M]
  (pi : (M ≃ₐ[K] M) → (E ≃ₐ[K] E)) (iota : E → M)
  (hpiiota : ∀ g x, iota (pi g x) = g (iota x))
  (hiota : ∀ x, M.val (iota x) = E.val x)
include hpiiota hiota

end CompatibleRestriction

/-! ### Restriction to an intermediate field in a tower -/

section Tower

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]
  (M : Type*) [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

/-- **`σ` restricts to the identity on `L` exactly when it fixes `L` pointwise.** Mathlib's
`AlgEquiv.restrictNormal_eq_one_iff` says this for an `IntermediateField`, while
`AlgEquiv.restrictNormal` itself is already stated for an abstract algebra `L`, so only the
characterisation needs transporting to a tower `K ⊆ L ⊆ M`. -/
theorem AlgEquiv.restrictNormal_eq_one_iff_algebraMap (σ : M ≃ₐ[K] M) :
    σ.restrictNormal L = 1 ↔ ∀ x : L, σ (algebraMap L M x) = algebraMap L M x := by
  constructor
  · intro h x
    rw [← AlgEquiv.restrictNormal_commutes σ L x, h, AlgEquiv.one_apply]
  · intro h
    ext x
    have hx := AlgEquiv.restrictNormal_commutes σ L x
    rw [h x] at hx
    exact (algebraMap L M).injective hx

/-- An automorphism of `M/K` comes from an automorphism of `M/L` exactly when its restriction to
`L` is the identity. -/
theorem AlgEquiv.mem_range_restrictScalarsHom_iff_restrictNormal_eq_one
    (σ : M ≃ₐ[K] M) :
    σ ∈ (AlgEquiv.restrictScalarsHom (S := L) K).range ↔ σ.restrictNormal L = 1 := by
  constructor
  · rintro ⟨τ, rfl⟩
    apply (AlgEquiv.restrictNormal_eq_one_iff_algebraMap K L M _).2
    intro x
    exact τ.commutes x
  · intro h
    let τ : M ≃ₐ[L] M := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv)
      ((AlgEquiv.restrictNormal_eq_one_iff_algebraMap K L M σ).1 h)
    exact ⟨τ, AlgEquiv.ext fun x ↦ by simp [τ]⟩

/-- The image of `Gal(M/L)` in `Gal(M/K)` under restriction of scalars is the kernel of
restriction to `L`. -/
theorem AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom :
    (AlgEquiv.restrictScalarsHom (S := L) K).range =
      (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L).ker := by
  ext σ
  rw [AlgEquiv.mem_range_restrictScalarsHom_iff_restrictNormal_eq_one K L M, MonoidHom.mem_ker,
    AlgEquiv.restrictNormalHom_apply_eq_restrictNormal]

end Tower

/-! ### Restriction to a simple normal subextension -/

section AdjoinSimple

open IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

end AdjoinSimple

/-! ### Automorphisms of the trivial subextension -/

section Bot

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

end Bot
