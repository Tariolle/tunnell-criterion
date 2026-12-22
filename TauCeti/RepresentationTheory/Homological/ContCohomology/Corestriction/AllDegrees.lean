/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.AllDegrees
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Trace.DegreeTwo


/-!
For an open subgroup `U` of finite index in a profinite group `G` and a discrete `G`-module `M`,
**corestriction** `cor : Hⁿ(U, M) ⟶ Hⁿ(G, M)` is defined on Mathlib's canonical continuous
cohomology in every degree `n`, with no cochain formula, as the composite

```text
Hⁿ(U, M) ≅ Hⁿ(G, Coind_U^G M) ⟶ Hⁿ(G, M)
```

of the inverse of Shapiro's isomorphism `TauCeti.ContinuousCohomology.shapiroIso` and the
coefficient map of the trace `Coind_U^G M → M`, `f ↦ ∑_{gU ∈ G ⧸ U} g • f g⁻¹`
(`TauCeti.DiscreteCoind.trace`). This is the coinduced-module construction of the transfer in
Brown, *Cohomology of Groups*, III §9; it is the classical cohomological corestriction of
Neukirch–Schmidt–Wingberg I §5, not the covariant functoriality of group *homology* that Mathlib's
`groupCohomology` files call by the same name.

The identity `cor ∘ res = [G : U]` (NSW (1.5.7)) rests on the unit `M → Coind_U^G M`,
`m ↦ (g ↦ g • m)`, of coinduction (`TauCeti.DiscreteCoind.unit`), through two facts: restriction
followed by the inverse of Shapiro's isomorphism is the coefficient map of the unit
(`TauCeti.ContinuousCohomology.res_comp_shapiroIso_inv`), and the trace of the unit is
multiplication by the index (`TauCeti.DiscreteCoind.trace_unit`). Corestriction is natural in the
coefficient module, and in degrees `0`, `1` and `2` it agrees, under the comparison isomorphisms
with the explicit inhomogeneous model, with the transversal formulas
`TauCeti.ContCohomology.explicitCor0`, `TauCeti.ContCohomology.explicitCor1` and
`TauCeti.ContCohomology.explicitCor2`.

The same construction applies to a smooth discrete representation `A : TopRep R G` over an
arbitrary ring `R`: `TauCeti.ContinuousCohomology.corestrictionTopRep` is the inverse of the
generic Shapiro isomorphism `TauCeti.ContinuousCohomology.shapiroIsoTopRep` followed by the
coefficient map of the trace morphism `TauCeti.coindTraceHom`. This is the corestriction used by
the projection formula for cup products over an arbitrary coefficient ring.

* `TauCeti.ContinuousCohomology.corestriction`: **corestriction** `Hⁿ(U, M) ⟶ Hⁿ(G, M)` in every
  degree, for an open finite-index subgroup `U` of a profinite group `G`.
* `TauCeti.ContinuousCohomology.corestrictionTopRep`: corestriction for smooth discrete
  representations over an arbitrary ring, for an open subgroup `U` of a profinite group `G`.

* `TauCeti.ContinuousCohomology.shapiroMap_comp_corestriction`: the Shapiro map followed by
  corestriction is the coefficient map of the trace;
  `TauCeti.ContinuousCohomology.shapiroMapTopRep_comp_corestrictionTopRep` is the same statement
  for smooth discrete representations over an arbitrary ring.
* `TauCeti.ContinuousCohomology.res_comp_corestriction`,
  `TauCeti.ContinuousCohomology.corestriction_res`: **`cor ∘ res = [G : U] • id`** in every degree.
* `TauCeti.ContinuousCohomology.corestriction_comp_res_eq_sum_of_trace_comp_unit`: `res ∘ cor`
  is a sum of maps once the trace followed by the unit splits as a matching sum on coinduced
  modules.
* `TauCeti.ContinuousCohomology.corestriction_naturality`: corestriction is natural in the
  coefficient module.
* `TauCeti.ContinuousCohomology.explicitH0Iso_corestriction`,
  `TauCeti.ContinuousCohomology.explicitH1AddEquivContinuousCohomology_corestriction`,
  `TauCeti.ContinuousCohomology.explicitH2AddEquivContinuousCohomology_corestriction`: agreement
  with the explicit corestrictions in degrees `0`, `1` and `2`.

* K. S. Brown, *Cohomology of Groups*, Chapter III, §9, the coinduced-module construction of the
  transfer, and (9.5).
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.5.7) and
  (1.6.4).
-/

public section

open CategoryTheory

namespace TauCeti.ContinuousCohomology

open TauCeti.ContCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : Subgroup G) (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-! ### Corestriction -/

variable [CompactSpace G] [TotallyDisconnectedSpace G] (hU : IsOpen (U : Set G)) [U.FiniteIndex]

/-- **Corestriction in every degree**, `cor : Hⁿ(U, M) ⟶ Hⁿ(G, M)`, for an open finite-index
subgroup `U` of a profinite group `G` and a discrete `G`-module `M`: the inverse of Shapiro's
isomorphism `Hⁿ(G, Coind_U^G M) ≅ Hⁿ(U, M)` followed by the coefficient map of the trace
`Coind_U^G M → M`, `f ↦ ∑_{gU} g • f g⁻¹`. This is the classical cohomological corestriction
(transfer), normalized by `cor ∘ res = [G : U]` (`res_comp_corestriction`), and it is characterized
by `shapiroMap_comp_corestriction`. -/
noncomputable def corestriction (n : ℕ) :
    continuousCohomology n (ofDiscreteModule ℤ U M) ⟶
      continuousCohomology n (ofDiscreteModule ℤ G M) :=
  (shapiroIso U (U.isClosed_of_isOpen hU) M n).inv ≫
    coeffMap (ofDiscreteModuleMap (DiscreteCoind.trace G U M).toAddMonoidHom.toIntLinearMap
      fun g f => _root_.map_smul (DiscreteCoind.trace G U M) g f) n

-- Not `@[simp]`: `corestriction` is the intended normal form, and this lemma unfolds it.
/-- The defining equation of corestriction: the inverse of Shapiro's isomorphism followed by the
coefficient map of the trace `Coind_U^G M → M`. -/
theorem corestriction_def (n : ℕ) :
    corestriction U M hU n =
      (shapiroIso U (U.isClosed_of_isOpen hU) M n).inv ≫
        coeffMap (ofDiscreteModuleMap (DiscreteCoind.trace G U M).toAddMonoidHom.toIntLinearMap
          fun g f => _root_.map_smul (DiscreteCoind.trace G U M) g f) n := (rfl)

/-- **The Shapiro map followed by corestriction is the coefficient map of the trace.** This is the
characteristic property of corestriction: it is the unique map `Hⁿ(U, M) ⟶ Hⁿ(G, M)` whose
composite with the Shapiro isomorphism is the coefficient map of `Coind_U^G M → M`. -/
@[reassoc (attr := simp)]
theorem shapiroMap_comp_corestriction (n : ℕ) :
    shapiroMap U M n ≫ corestriction U M hU n =
      coeffMap (ofDiscreteModuleMap (DiscreteCoind.trace G U M).toAddMonoidHom.toIntLinearMap
        fun g f => _root_.map_smul (DiscreteCoind.trace G U M) g f) n := by
  rw [corestriction_def, ← Category.assoc, shapiroMap_shapiroIso_inv, Category.id_comp]

/-! ### Naturality in the coefficients -/

section Naturality

variable {N : Type u} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
  [DistribMulAction G N] [ContinuousSMul G N] (f : M →+[G] N)

end Naturality

/-! ### Agreement with the explicit corestrictions -/

/-- **In degree two, corestriction is the explicit transversal formula** of
`TauCeti.ContCohomology.explicitCor2`, under the comparisons of `H²` with the canonical carrier.
The degree-two comparison for `U` needs `U` to be locally compact, which holds because `U` is
closed in the compact group `G`. -/
theorem explicitH2AddEquivContinuousCohomology_corestriction (x : H2 U M) :
    haveI : LocallyCompactSpace U := (U.isClosed_of_isOpen hU).locallyCompactSpace
    corestriction U M hU 2 (explicitH2AddEquivContinuousCohomology U M x) =
      explicitH2AddEquivContinuousCohomology G M (explicitCor2 G M U hU x) := by
  have : LocallyCompactSpace U := (U.isClosed_of_isOpen hU).locallyCompactSpace
  set y := (explicitShapiro2 G U M (U.isClosed_of_isOpen hU)).symm x with hy
  have hx : explicitH2AddEquivContinuousCohomology U M x =
      shapiroMap U M 2 (explicitH2AddEquivContinuousCohomology G (DiscreteCoind G U M) y) := by
    rw [explicitH2AddEquivContinuousCohomology_shapiroMap, hy, ← explicitShapiro2_apply _ _ _
      (U.isClosed_of_isOpen hU), AddEquiv.apply_symm_apply]
  -- As in degree one: the class `x` is the Shapiro image of `y`, so corestriction of `x` is the
  -- coefficient map of the trace on `y`, which is the explicit coefficient map of the trace.
  rw [hx, ← ConcreteCategory.comp_apply, shapiroMap_comp_corestriction,
    explicitH2AddEquivContinuousCohomology_coeffMap, explicitCor2_eq_explicitCoeff2_trace hU,
    AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, ← hy]

/-! ### Corestriction for smooth discrete topological representations -/

section TopRep

universe v

variable {R : Type v} [Ring R] [TopologicalSpace R]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] (U : Subgroup G)

-- Not `@[simp]`: `corestrictionTopRep` is the intended normal form, and this lemma unfolds it.

end TopRep

end TauCeti.ContinuousCohomology
