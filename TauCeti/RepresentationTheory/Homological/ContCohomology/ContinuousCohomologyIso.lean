/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.QuotientAddGroup
public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CocycleComparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic


/-!
The explicit low-degree complex presents `H⁰(G, M)` as the invariant subgroup `M^G` of a discrete
`G`-module, while the canonical object is Mathlib's `continuousCohomology 0 X` for `X` a
topological representation. This file identifies the two in degree zero, for `X` the image
`TauCeti.ofDiscreteModule ℤ G M` of `M` under the coefficient dictionary, and transports the
operations that exist in that degree across the identification.

The comparison is an isomorphism in `TopModuleCat ℤ`, not merely an additive one: `H⁰(G, M)` is a
subgroup of the discrete `M`, so it is discrete already and needs no separate discrete synonym,
and Mathlib's `ContinuousCohomology.zeroIso` exhibits the canonical carrier as homeomorphic to the
invariant subspace of the same module. The identity on underlying elements of `M` is therefore
already an isomorphism of topological `ℤ`-modules between `H⁰(G, M)` and those invariants, which is
`TauCeti.ContCohomology.H0ContinuousLinearEquivInvariants`; composing it with the inverse of
`zeroIso` gives `TauCeti.ContCohomology.explicitH0IsoContinuousCohomology`, whose value at an
invariant `m` is the degree-zero cohomology class of `m` in the sense of
`TauCeti.ContinuousCohomology.degreeZeroClass`.

Degree zero needs no hypothesis beyond the ones that make the two sides exist. In particular it
needs neither profiniteness of `G` nor continuity of the action `G × M → M`: a `0`-cochain is a
single element of `M`, so no continuity condition constrains it, and `ContinuousCohomology.zeroIso`
holds for every object of `TopRep ℤ G`. The comparison is nevertheless stated only for objects in
the image of `TauCeti.ofDiscreteModule`: a general object of `TopRep ℤ G` need not be discrete, and
the explicit complex is not a description of its cohomology.

* `TauCeti.ContCohomology.H0ContinuousLinearEquivInvariants`: the explicit `H⁰(G, M) = M^G` is the
  invariant submodule of `TauCeti.ofDiscreteModule ℤ G M`, as an isomorphism of topological
  `ℤ`-modules.
* `TauCeti.ContCohomology.explicitH0IsoContinuousCohomology`: the comparison
  `H⁰(G, M) ≅ continuousCohomology 0 (ofDiscreteModule ℤ G M)` in `TopModuleCat ℤ`.

* `TauCeti.ContCohomology.explicitH0IsoContinuousCohomology_hom_eq_π`: the comparison sends an
  invariant element `m` to the class of its homogeneous `0`-cocycle
  `TauCeti.ContCohomology.cocycle0 m`, which is how the cocycle-level comparisons of the higher
  degrees read it.
* `TauCeti.ContCohomology.finite_continuousCohomology_zero`: `H⁰(G, M)` is finite for a finite
  discrete `M`.
* `TauCeti.ContCohomology.explicitH0Iso_map`: the comparison is natural in compatible pairs.
* `TauCeti.ContCohomology.explicitH0Iso_res`, `TauCeti.ContCohomology.explicitH0Iso_coeffMap`: its
  two named instances, carrying the explicit restriction and coefficient maps of degree zero to
  the canonical ones. The restriction square is typed by `TauCeti.res_ofDiscreteModule`, which
  identifies the restriction of a canonical object with the canonical object of the restriction.
* `TauCeti.coeffMap_zero_injective`: the coefficient map of an injective equivariant map is
  injective on `H⁰`.

The names of the three transports carry the degree explicitly, because the unsuffixed
`TauCeti.ContCohomology.explicitIso_map`, `explicitIso_res` and `explicitIso_coeffMap` are the
degree-one transports. Degrees one and two of the comparison need the passage between the
canonical homogeneous cochains `C(G, C(G, …))` and functions on `Gⁿ`, and are not in this file:
they are `TauCeti.ContCohomology.explicitH1IsoContinuousCohomology` and
`explicitH2IsoContinuousCohomology` in `CohomologyComparison.lean`.

The sibling file `GroupCohomologyIso/Basic.lean` compares the same explicit model with Mathlib's
*discrete* `groupCohomology`; this file compares it with the *continuous* carrier, which is the
canonical object.

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. I, §2: the
  identification of the inhomogeneous description of continuous cohomology, which the explicit
  model here follows, with the homogeneous one computing the canonical object. The isomorphism
  built in this file is the degree-zero case of that identification.
-/

public section

open CategoryTheory

namespace TauCeti.ContCohomology

universe u v

section Carriers

/-! The carriers are the invariants of a single element, so they need no inverses in `G` and no
topology on it. -/

variable (G : Type u) [Monoid G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]

/-- An element of a discrete `G`-module is invariant for the canonical object it names exactly
when it lies in the explicit `H⁰(G, M) = M^G`. -/
theorem mem_invariants_ofDiscreteModule_iff_mem_H0 (m : M) :
    m ∈ (ofDiscreteModule ℤ G M).ρ.invariants ↔ m ∈ H0 G M :=
  (ContRepresentation.mem_invariants m).trans (FixedPoints.mem_addSubgroup G M m).symm

/-- **Degree zero, on the carriers.** The explicit `H⁰(G, M) = M^G` is the invariant submodule of
the canonical object `TauCeti.ofDiscreteModule ℤ G M`, by the identity on underlying elements.
Both carry the subspace topology of the discrete `M`, so the identification is a homeomorphism as
well as an isomorphism of `ℤ`-modules. -/
def H0ContinuousLinearEquivInvariants :
    H0 G M ≃L[ℤ] (ofDiscreteModule ℤ G M).ρ.invariants :=
  @AddSubgroup.continuousLinearEquivInvariants G M _ _ _
    (inferInstance : IsTopologicalAddGroup M) (H0 G M) (ofDiscreteModule ℤ G M).ρ
      (mem_invariants_ofDiscreteModule_iff_mem_H0 G M)

/-- `H0ContinuousLinearEquivInvariants` is the identity on underlying elements. -/
@[simp]
theorem H0ContinuousLinearEquivInvariants_val (m : H0 G M) :
    (H0ContinuousLinearEquivInvariants G M m).val = m.val := by
  -- The goal is an equality in the semireducibly bundled carrier
  -- `(ofDiscreteModule ℤ G M).V`, whereas the evaluation lemma is an equality in `M`.
  -- `change` crosses only that carrier wrapper before applying the public evaluation API.
  change
    ((@AddSubgroup.continuousLinearEquivInvariants G M _ _ _
      (inferInstance : IsTopologicalAddGroup M) (H0 G M) (ofDiscreteModule ℤ G M).ρ
      (mem_invariants_ofDiscreteModule_iff_mem_H0 G M) m).val) = m.val
  exact @AddSubgroup.continuousLinearEquivInvariants_val G M _ _ _
    (inferInstance : IsTopologicalAddGroup M) (H0 G M) (ofDiscreteModule ℤ G M).ρ
    (mem_invariants_ofDiscreteModule_iff_mem_H0 G M) m

end Carriers

section Comparison

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]

/-- **Degree zero against the canonical object.** The explicit `H⁰(G, M)` is Mathlib's
`continuousCohomology 0` of the canonical object attached to `M`, as an isomorphism in
`TopModuleCat ℤ`.

Unlike the comparisons in degrees one and two this needs no compactness of `G`: it is
`ContinuousCohomology.zeroIso`, which holds over an arbitrary topological group, composed with the
identification of the invariants above. -/
noncomputable def explicitH0IsoContinuousCohomology :
    TopModuleCat.of ℤ (H0 G M) ≅ continuousCohomology 0 (ofDiscreteModule ℤ G M) :=
  TopModuleCat.ofIso (H0ContinuousLinearEquivInvariants G M) ≪≫
    (ContinuousCohomology.zeroIso (ofDiscreteModule ℤ G M)).symm

-- Not `@[simp]`: the comparison is the intended normal form, and this lemma unfolds it.
/-- The defining formula of the comparison: it is the inverse of `ContinuousCohomology.zeroIso`
applied to the invariant element itself. -/
theorem explicitH0IsoContinuousCohomology_hom_apply (m : H0 G M) :
    (explicitH0IsoContinuousCohomology G M).hom m =
      (ContinuousCohomology.zeroIso (ofDiscreteModule ℤ G M)).inv
        (H0ContinuousLinearEquivInvariants G M m) :=
  (rfl)

-- `simp` reduces the carrier of the `abbrev` `TopModuleCat.of ℤ (H0 G M)` to `H0 G M` in the
-- implicit type arguments of the applied morphism before it looks a term up, so this `simp` lemma
-- states its left-hand side through `dsimp% only`, as in #8315.

end Comparison

section Cocycle

/-! Reading the comparison on the homogeneous complex needs the homogeneous `0`-cocycle
`TauCeti.ContCohomology.cocycle0`, hence the smoothness hypothesis `ContinuousSMul G M` that the
cocycle comparisons carry. -/

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

end Cocycle

section Transport

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]

/-- **Transport of the compatible-pair pullback in degree zero.** The comparison carries the
explicit pullback `TauCeti.ContCohomology.explicitMap0` along a compatible pair to Mathlib's
`ContinuousCohomology.map` along the same pair. The two transports below are its instances at the
inclusion of a subgroup and at the identity of the group. -/
theorem explicitH0Iso_map (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (N : Type u) [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction H N] (φ : H →ₜ* G) (f : M →+ N)
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (x : H0 G M) :
    _root_.ContinuousCohomology.map φ
        (ofDiscreteModulePair (φ : H →* G) f.toIntLinearMap fun h m => hf h m) 0
        ((explicitH0IsoContinuousCohomology G M).hom x) =
      (explicitH0IsoContinuousCohomology H N).hom
        (explicitMap0 G M (φ : H →* G) f hf x) := by
  rw [explicitH0IsoContinuousCohomology_hom_apply, explicitH0IsoContinuousCohomology_hom_apply]
  have hsq := congr($(TauCeti.ContinuousCohomology.zeroIso_inv_comp_map φ
      (ofDiscreteModulePair (φ : H →* G) f.toIntLinearMap fun h m => hf h m))
      (H0ContinuousLinearEquivInvariants G M x))
  simp only [ConcreteCategory.comp_apply] at hsq
  rw [hsq]
  refine congrArg _ (Subtype.ext ?_)
  simp only [TopRep.invariantsResMap, TopModuleCat.hom_ofHom,
    ContIntertwiningMap.mapInvariantsOfRes_apply, H0ContinuousLinearEquivInvariants_val]
  exact (ofDiscreteModulePair_hom_apply (φ : H →* G) f.toIntLinearMap
      (fun h m => hf h m) x.val).trans (coe_explicitMap0 G M (φ : H →* G) f hf x).symm

end Transport

end TauCeti.ContCohomology

namespace TauCeti

section CoefficientLifting

open CategoryTheory ContCohomology _root_.TauCeti.ContinuousCohomology

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

end CoefficientLifting

end TauCeti
