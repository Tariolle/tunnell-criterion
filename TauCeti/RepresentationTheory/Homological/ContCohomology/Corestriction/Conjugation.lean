/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.AllDegrees
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.GroupTheory.GroupAction.FixedPoints
public import Mathlib.RepresentationTheory.Continuous.TopRep
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.Topology.Algebra.Group.LocallyConstant
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
public import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Basic
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.Submonoid.MulAction
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.IterateAct
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Action.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.RepresentationTheory.Continuous.Basic


/-!
Let `U` be an open subgroup of finite index in a profinite group `G`, let `g : G`, and let
`V = gUg⁻¹`. Conjugation `κ : V → U`, `v ↦ g⁻¹ v g`, together with the action of `g` on a discrete
`G`-module `M`, is a compatible pair, and so induces a map `(g)_* : Hⁿ(U, M) ⟶ Hⁿ(V, M)`. This file
proves that corestriction does not see it, in every degree:

```text
cor_V ∘ (g)_* = cor_U : Hⁿ(U, M) ⟶ Hⁿ(G, M).
```

Corestriction from a subgroup therefore depends on that subgroup only through its conjugacy class,
once the subgroups in the class are identified by conjugation; for instance, corestriction along a
finite field extension `L/K` does not depend on the embedding of `L` into the separable closure of
`K` (`TauCeti.galoisCor_embedding_independent`).

The proof runs through Shapiro's lemma, by which corestriction is the coefficient map of the trace
`Coind_U^G M → M` read through the Shapiro isomorphism. Conjugation by `g` gives a `G`-equivariant
map of coinduced modules `TauCeti.DiscreteCoind.conj : Coind_U^G M → Coind_V^G M`,
`f ↦ (x ↦ g • f (g⁻¹ x))`, which commutes with the traces (`TauCeti.DiscreteCoind.trace_conj`).
On the Shapiro side, the two ways of passing from `Hⁿ(G, Coind_U^G M)` to `Hⁿ(V, M)` differ by the
compatible pair of the inner automorphism `x ↦ g⁻¹ x g` of `G` and the action of `g`, which acts
trivially on cohomology (`TauCeti.ContinuousCohomology.map_eq_id_of_inner`).

In degree one the same statement holds in the explicit inhomogeneous model over an arbitrary
topological group, with no compactness of `G` and no discreteness of `M`
(`TauCeti.ContCohomology.explicitCor1_explicitMap1_of_conj`). There it is an identity of
cochains: right multiplication by `g⁻¹` is a bijection `G ⧸ U → G ⧸ V`, a transversal `t` of `U`
gives the transversal `t' (xg⁻¹V) = t (xU) g⁻¹` of `V`, the transversal words are conjugate,
`ℓ^{t'}_{xg⁻¹V}(γ) = g ℓᵗ_{xU}(γ) g⁻¹`, and so the corestriction cochain of the conjugated cocycle
`v ↦ g • c (g⁻¹ v g)` for `t'` is the corestriction cochain of `c` for `t`.

For a normal subgroup `V`, conjugation `v ↦ g⁻¹ v g` of `V` and the action of `g` form a
compatible pair, which induces the endomorphism `(g)_*` of `Hⁿ(V, M)`
(`TauCeti.ContinuousCohomology.conjNormalMap`), the conjugation through which NSW (3.3.11)
describes the kernel of corestriction. Under Shapiro's map it is the coefficient map
of the conjugation `f ↦ (x ↦ g • f (g⁻¹ x))` of `Coind_V^G M`.

* `TauCeti.ContinuousCohomology.conjNormalMap`: the conjugation `(g)_*` on `Hⁿ(V, M)` for a normal
  subgroup `V`, in every degree.

* `TauCeti.ContinuousCohomology.shapiroMap_comp_map_of_conj`: the Shapiro maps intertwine the
  conjugation `(g)_*` with the coefficient map of the conjugation of coinduced modules.
* `TauCeti.ContinuousCohomology.map_comp_corestriction_of_conj`: corestriction from `gUg⁻¹`
  after conjugation `(g)_*` is corestriction from `U`, in every degree.
* `TauCeti.trivialF2Map_comp_trivialF2CorMap_of_conj`: the same statement with trivial `𝔽₂`
  coefficients, where `(g)_*` is pullback along `κ`.
* `TauCeti.ContCohomology.explicitCor1_explicitMap1_of_conj`: the same statement in degree one
  for the explicit inhomogeneous model, over any topological group, with the transversal
  corestriction `explicitCor1`.
* `TauCeti.ContCohomology.explicitCor2_explicitMap2_of_conj`: the same statement in degree two
  for the explicit inhomogeneous model, with the transversal corestriction `explicitCor2`.
* `TauCeti.ContinuousCohomology.shapiroMap_comp_conjNormalMap`: for a normal subgroup, Shapiro's
  map intertwines `(g)_*` with the conjugation of `Coind_V^G M`.
* `TauCeti.ContinuousCohomology.conjNormalMap_one`,
  `TauCeti.ContinuousCohomology.conjNormalMap_comp`: `g ↦ (g)_*` is an action of `G` on
  `Hⁿ(V, M)`, `(1)_* = 𝟙` and `(g)_* ≫ (h)_* = (h * g)_*`.
* `TauCeti.ContinuousCohomology.conjNormalMap_naturality`: `(g)_*` is natural in the
  coefficients.
* `TauCeti.ContinuousCohomology.conjNormalMap_eq_map_of_smul_eq_self`: with trivial coefficients,
  `(g)_*` is the pullback along conjugation alone.
* `TauCeti.eqToHom_conjNormalMap_eqToHom`: with trivial `𝔽₂` coefficients, `(g)_*` is
  `TauCeti.trivialF2Map` along the conjugation `u ↦ g⁻¹ u g` of the normal subgroup.

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §5,
  for the conjugation maps `g_*` and their compatibility with corestriction.
* K. S. Brown, *Cohomology of Groups*, Chapter III, §§8–9, for conjugation on cohomology and the
  coinduced-module construction of the transfer.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v

/-! ### Corestriction and conjugation -/

namespace ContinuousCohomology

open TauCeti.ContCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (U V : Subgroup G) (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]
  (g : G) (κ : V →ₜ* U) (hκ : ∀ v : V, (κ v : G) = g⁻¹ * v * g)
  (f : TopRep.res (κ : V →* U) (ofDiscreteModule ℤ U M) ⟶ ofDiscreteModule ℤ V M)
  (hf : ∀ m : M, f.hom m = g • m)

omit [CompactSpace G] [TotallyDisconnectedSpace G] [ContinuousSMul G M] in
include hκ hf in
/-- **The Shapiro map intertwines conjugation**: Shapiro's map for `U` followed by the conjugation
`(g)_*` is the coefficient map of the conjugation `Coind_U^G M → Coind_V^G M` followed by Shapiro's
map for `V`. Both are compatible-pair maps from `Hⁿ(G, Coind_U^G M)` to `Hⁿ(V, M)`; they differ by
the pair of the inner automorphism `x ↦ g⁻¹ x g` of `G` and the action of `g`, which induces the
identity (`exists_map_eq_id_conj_smul`, the step that uses local compactness of `G`). -/
theorem shapiroMap_comp_map_of_conj [LocallyCompactSpace G] (n : ℕ) :
    shapiroMap U M n ≫ _root_.ContinuousCohomology.map κ f n =
      coeffMap (ofDiscreteModuleMap
          (DiscreteCoind.conj U V M g
            (V.le_map_conj_of_forall_coe_eq U g κ hκ)).toAddMonoidHom.toIntLinearMap
          fun h F => _root_.map_smul (DiscreteCoind.conj U V M g
            (V.le_map_conj_of_forall_coe_eq U g κ hκ)) h F) n ≫
        shapiroMap V M n := by
  have hVU := V.le_map_conj_of_forall_coe_eq U g κ hκ
  let X := ofDiscreteModule ℤ G (DiscreteCoind G U M)
  obtain ⟨c, B, hc, hBΦ, hB⟩ := exists_map_eq_id_conj_smul (DiscreteCoind G U M) g n
  -- Both sides are the compatible pair of `v ↦ g⁻¹ v g` and `Φ ↦ g • Φ 1`; on the left this needs
  -- the inner pair, which induces the identity.
  let F : DiscreteCoind G U M →ₗ[ℤ] M :=
    ((DistribSMul.toAddMonoidHom M g).comp (DiscreteCoind.eval G U M)).toIntLinearMap
  have hF (v : V) (Φ : DiscreteCoind G U M) :
      F ((ContinuousMonoidHom.subgroupSubtype U).comp κ v • Φ) = v • F Φ := by
    simp only [F, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_comp, Function.comp_apply,
      DiscreteCoind.eval_apply, DistribSMul.toAddMonoidHom_apply, DiscreteCoind.coe_smul, one_mul,
      ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.subgroupSubtype_apply,
      DiscreteCoind.apply_coe, Subgroup.smul_def]
    rw [hκ, smul_smul, smul_smul]
    congr 1
    group
  have hFΦ (Φ : DiscreteCoind G U M) : F Φ = g • Φ 1 := by simp [F]
  let Ψ := ofDiscreteModuleMap (DiscreteCoind.conj U V M g hVU).toAddMonoidHom.toIntLinearMap
    fun h Φ => _root_.map_smul (DiscreteCoind.conj U V M g hVU) h Φ
  let evV := ofDiscreteModulePair (ContinuousMonoidHom.subgroupSubtype V : V →* G)
    (DiscreteCoind.eval G V M).toIntLinearMap fun v Φ => eval_subgroupSubtype_smul G V M v Φ
  -- A coefficient map followed by a compatible-pair map is a single compatible-pair map.
  have hΨ : coeffMap Ψ n ≫ _root_.ContinuousCohomology.map _ evV n =
      _root_.ContinuousCohomology.map (ContinuousMonoidHom.subgroupSubtype V)
        ((TopRep.resFunctor _).map Ψ ≫ evV) n := by
    rw [← map_comp_coeffMap _ _ evV Ψ (𝟙 _) (Category.comp_id _).symm, coeffMap_id,
      Category.comp_id]
  -- Write both sides as single compatible-pair maps, inserting the inner pair on the left.
  symm
  rw [shapiroMap_def, shapiroMap_def, ← _root_.ContinuousCohomology.map_comp (X := X), hΨ,
    ← Category.id_comp (_root_.ContinuousCohomology.map _ _ n), ← hB,
    ← _root_.ContinuousCohomology.map_comp (X := X) c]
  refine map_congr (ContinuousMonoidHom.ext fun v => by simp [hc, hκ]) ?_ n
  -- Both coefficient maps send `Φ` to `g • Φ 1`.
  refine HEq.trans (ofDiscreteModulePair_heq_of_hom_apply
    (MonoidHom.ext fun v => by simp [hc, hκ]) F (fun v Φ => hF v Φ) _ ?_).symm
    (heq_of_eq (ofDiscreteModulePair_eq_of_hom_apply _ F (fun v Φ => hF v Φ) _ ?_))
  · intro Φ
    let BV := (TopRep.resFunctor (ContinuousMonoidHom.subgroupSubtype V : V →* G)).map B
    let ΨV := (TopRep.resFunctor (ContinuousMonoidHom.subgroupSubtype V : V →* G)).map Ψ
    refine (TopRep.comp_apply BV (ΨV ≫ evV) Φ).trans ((TopRep.comp_apply ΨV evV _).trans ?_)
    have h₂ : ΨV.hom (g • Φ) = DiscreteCoind.conj U V M g hVU (g • Φ) :=
      ofDiscreteModuleMap_hom_apply (G := G) _
        (fun h Φ => _root_.map_smul (DiscreteCoind.conj U V M g hVU) h Φ) (g • Φ)
    refine (congrArg evV.hom ((congrArg ΨV.hom (hBΦ Φ)).trans h₂)).trans ?_
    refine (ofDiscreteModulePair_hom_apply (ContinuousMonoidHom.subgroupSubtype V : V →* G)
      (DiscreteCoind.eval G V M).toIntLinearMap
      (fun v Φ => eval_subgroupSubtype_smul G V M v Φ) _).trans
      ((DiscreteCoind.eval_apply (A := M) _).trans ?_)
    rw [hFΦ, DiscreteCoind.conj_apply, DiscreteCoind.coe_smul, mul_one, inv_mul_cancel]
  · intro Φ
    refine (TopRep.comp_apply _ _ _).trans ((hf _).trans ?_)
    exact (congrArg (fun m : M => g • m) ((ofDiscreteModulePair_hom_apply _ _ _ Φ).trans
      (DiscreteCoind.eval_apply Φ))).trans (hFΦ Φ).symm

include hκ hf in
/-- **Corestriction is invariant under conjugation**, in every degree: for `g : G`, an open
subgroup `U` of finite index and `V = gUg⁻¹`, corestriction from `V` after the conjugation
`(g)_* : Hⁿ(U, M) ⟶ Hⁿ(V, M)` is corestriction from `U`. Here `(g)_*` is the map of the compatible
pair of `κ : V → U`, `v ↦ g⁻¹ v g`, and the action of `g` on `M`; both are taken as hypotheses on
their values, so that the statement applies to any presentation of the pair. -/
@[reassoc]
theorem map_comp_corestriction_of_conj (hVU : V = U.map (MulAut.conj g).toMonoidHom)
    (hU : IsOpen (U : Set G)) [U.FiniteIndex]
    (hV : IsOpen (V : Set G)) [V.FiniteIndex] (n : ℕ) :
    _root_.ContinuousCohomology.map κ f n ≫ corestriction V M hV n = corestriction U M hU n := by
  have := isIso_shapiroMap U (U.isClosed_of_isOpen hU) M n
  rw [← cancel_epi (shapiroMap U M n), shapiroMap_comp_corestriction,
    reassoc_of% (shapiroMap_comp_map_of_conj U V M g κ hκ f hf n),
    shapiroMap_comp_corestriction, ← coeffMap_comp]
  -- It remains that the conjugation map of coinduced modules commutes with the traces.
  congr 1
  set Ψ := ofDiscreteModuleMap (DiscreteCoind.conj U V M g hVU.le).toAddMonoidHom.toIntLinearMap
    fun h Φ => _root_.map_smul (DiscreteCoind.conj U V M g hVU.le) h Φ
  set τV := ofDiscreteModuleMap (DiscreteCoind.trace G V M).toAddMonoidHom.toIntLinearMap
    fun h Φ => _root_.map_smul (DiscreteCoind.trace G V M) h Φ
  set τU := ofDiscreteModuleMap (DiscreteCoind.trace G U M).toAddMonoidHom.toIntLinearMap
    fun h Φ => _root_.map_smul (DiscreteCoind.trace G U M) h Φ
  refine TopRep.hom_ext (DFunLike.ext _ _ fun (Φ : DiscreteCoind G U M) => ?_)
  have h₁ : (Ψ ≫ τV).hom Φ = τV.hom (Ψ.hom Φ) := TopRep.comp_apply Ψ τV Φ
  have h₂ : Ψ.hom Φ = DiscreteCoind.conj U V M g hVU.le Φ := ofDiscreteModuleMap_hom_apply _ _ Φ
  have h₃ : τV.hom (DiscreteCoind.conj U V M g hVU.le Φ) =
      DiscreteCoind.trace G V M (DiscreteCoind.conj U V M g hVU.le Φ) :=
    ofDiscreteModuleMap_hom_apply _ _ _
  have h₄ : τU.hom Φ = DiscreteCoind.trace G U M Φ := ofDiscreteModuleMap_hom_apply _ _ Φ
  exact ((h₁.trans (congrArg τV.hom h₂)).trans h₃).trans
    ((DiscreteCoind.trace_conj g hVU Φ).trans h₄.symm)

end ContinuousCohomology

/-! ### Conjugation on the cohomology of a normal subgroup -/

namespace ContinuousCohomology

open TauCeti.ContCohomology

-- `v ↦ g⁻¹ v g` is `ContinuousAut.conjNormal g⁻¹`, read as a continuous endomorphism of `V`
-- by `ContinuousMonoidHom.toContinuousMonoidHom`, as for `ContinuousAut.conj` above.

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (V : Subgroup G) [V.Normal]
  (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M]

-- Not `@[simp]`: `conjNormalMap` is the intended normal form, and this lemma unfolds it.

end ContinuousCohomology

/-! ### Trivial `𝔽₂` coefficients -/


namespace ContCohomology

/-! ### Degree one in the explicit model -/

section DegreeOne

variable {G : Type u} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  (U V : Subgroup G) (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex


end DegreeOne

/-! ### Degree two in the explicit model -/

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (U V : Subgroup G) (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- **Degree-two corestriction is invariant under conjugation**, in the explicit inhomogeneous
model: for `g : G`, an open subgroup `U` of finite index and `V = gUg⁻¹`, the explicit
corestriction from `V` after the conjugation `(g)_* : H²(U, M) → H²(V, M)` is the explicit
corestriction from `U`. As in `TauCeti.ContinuousCohomology.map_comp_corestriction_of_conj`,
`(g)_*` is the map of the compatible pair of `κ : V → U`, `v ↦ g⁻¹ v g`, and the action `f` of
`g` on `M`, both given through their values. -/
theorem explicitCor2_explicitMap2_of_conj (g : G) (κ : V →ₜ* U)
    (hκ : ∀ v : V, (κ v : G) = g⁻¹ * v * g) (f : M →+ M) (hf : ∀ m : M, f m = g • m)
    (hVU : V = U.map (MulAut.conj g).toMonoidHom) (hU : IsOpen (U : Set G)) [U.FiniteIndex]
    (hV : IsOpen (V : Set G)) [V.FiniteIndex] (x : H2 U M) :
    explicitCor2 G M V hV (explicitMap2 U M V M κ f continuous_of_discreteTopology
      (fun v m => by
        simp only [hf, Subgroup.smul_def, hκ, smul_smul, mul_assoc, mul_inv_cancel_left]) x) =
      explicitCor2 G M U hU x := by
  have : LocallyCompactSpace U := (U.isClosed_of_isOpen hU).locallyCompactSpace
  have : LocallyCompactSpace V := (V.isClosed_of_isOpen hV).locallyCompactSpace
  -- Transport to the canonical carrier, where the statement is
  -- `ContinuousCohomology.map_comp_corestriction_of_conj` in degree two.
  refine (explicitH2AddEquivContinuousCohomology G M).injective ?_
  rw [← ContinuousCohomology.explicitH2AddEquivContinuousCohomology_corestriction,
    ← ContinuousCohomology.explicitH2AddEquivContinuousCohomology_corestriction,
    ← explicitH2AddEquivContinuousCohomology_map U M V M κ f _ x, ← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom (ContinuousCohomology.map_comp_corestriction_of_conj U V M g κ hκ
    _ (fun m => (ofDiscreteModulePair_hom_apply _ _ _ m).trans (hf m)) hVU hU hV 2) _

end ContCohomology

end TauCeti
