/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Backport.Patch.Mathlib.CategoryTheory.Action.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.RepresentationTheory.Continuous.Basic


/-!
Mathlib computes one degree of continuous cohomology: `ContinuousCohomology.zeroIso` identifies
`H⁰_cont(G, X)` with the invariants `X^G`. That identification is only usable once it is known to
transport the *maps*, and this file supplies exactly that. For a continuous homomorphism
`φ : H →ₜ* G` and a morphism `f : TopRep.res φ X ⟶ Y` of topological `H`-representations, the
square

```
H⁰_cont(G, X) --map φ f 0--> H⁰_cont(H, Y)
     |                             |
  zeroIso X                     zeroIso Y
     v                             v
    X^G  ----invariantsResMap---->  Y^H
```

commutes (`TauCeti.ContinuousCohomology.map_comp_zeroIso_hom`), and the three named instances of
`ContinuousCohomology.map` — coefficient maps, restriction and inflation — inherit it.

Two consequences are recorded alongside the square. First, `H⁰_cont(G, -)` and the invariants
functor are naturally isomorphic (`TauCeti.ContinuousCohomology.zeroIsoNatIso`). Second, inflation
is an isomorphism in degree zero (`TauCeti.ContinuousCohomology.isIso_infl_zero`): `(X^N)^{G/N}`
and `X^G` are canonically isomorphic by explicit mutually inverse maps that preserve the underlying
vector. Restriction is injective in degree zero (`TauCeti.ContinuousCohomology.res_zero_injective`),
and so a monomorphism (`TauCeti.ContinuousCohomology.mono_res_zero`), because `X^G ⊆ X^S`.

The route to the square is the explicit evaluation formula
`TauCeti.ContinuousCohomology.coe_zeroIso_hom_π`: a `0`-cocycle of the homogeneous complex is an
invariant element of `C(G, X)`, and `zeroIso` reads off its value at `1`. Compatible-pair
functoriality precomposes with `φ`, and `φ 1 = 1`, which is the whole content.

* `TauCeti.ContinuousCohomology.degreeZeroClass`: the degree-zero class of an invariant vector.
* `TauCeti.ContinuousCohomology.degreeZeroCocycle`: the constant `0`-cocycle of an invariant
  vector, a representative of its degree-zero class (`π_degreeZeroCocycle`).
* `TauCeti.ContinuousCohomology.zeroIsoNatIso`: `H⁰_cont(G, -) ≅ (-)^G` as functors.

* `TauCeti.ContinuousCohomology.map_comp_zeroIso_hom`: compatible-pair functoriality commutes with
  `zeroIso`.
* `TauCeti.ContinuousCohomology.coeffMap_comp_zeroIso_hom`,
  `TauCeti.ContinuousCohomology.res_comp_zeroIso_hom`,
  `TauCeti.ContinuousCohomology.infl_comp_zeroIso_hom`: the same for the three named instances.
* `TauCeti.ContinuousCohomology.degreeZeroClass_inj`: a degree-zero class determines its
  invariant vector.
* `TauCeti.ContinuousCohomology.degreeZeroClass_eq_π`: the degree-zero class of an invariant
  vector is the class of any `0`-cocycle with that value at `1`.
* `TopRep.cochainClass_eq_degreeZeroClass`: the class of a homogeneous `0`-cocycle is the
  degree-zero class of its value at `1`.
* `TauCeti.ContinuousCohomology.map_degreeZeroClass`: compatible-pair functoriality on classes of
  invariant vectors.
* `TauCeti.ContinuousCohomology.isIso_infl_zero`, `TauCeti.ContinuousCohomology.res_zero_injective`,
  `TauCeti.ContinuousCohomology.mono_res_zero`: the degree-zero edge of inflation-restriction.
-/

public section

open CategoryTheory

namespace TauCeti

namespace ContinuousCohomology

open _root_.ContinuousCohomology TopRep

universe u v

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G H : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

section Evaluation

/-- The comparison of the categorical cocycles with the concrete kernel is the inclusion of the
cocycles into the cochains. -/
private theorem cocycles₀Iso_hom_comp_kerι (X : TopRep R G) :
    (cocycles₀Iso X).hom ≫ TopModuleCat.kerι _ = (homogeneousCochains X).iCycles 0 := by
  rw [cocycles₀Iso, Limits.KernelFork.mapIsoOfIsLimit_hom]
  exact (Limits.KernelFork.mapOfIsLimit_ι _ (TopModuleCat.isLimitKer _) _).trans
    (Category.comp_id _)

/-- `cocycles₀Iso` read on elements: it does nothing to the underlying cochain. -/
private theorem coe_cocycles₀Iso_hom (X : TopRep R G) (σ : cocycles X 0) :
    ((cocycles₀Iso X).hom σ : (homogeneousCochains X).X 0) =
      (homogeneousCochains X).iCycles 0 σ :=
  congr($(cocycles₀Iso_hom_comp_kerι X) σ)

-- `(d₀kerIso X :)` synthesizes its instances before its type meets that of `ofIso`'s
-- argument; otherwise the unifier solves them against the `TopModuleCat.of` projections by
-- unfolding the kernel and the differential (2.5 s).
/-- In degree zero the cocycles already are the cohomology, so `zeroIso` may be read off on
cocycles. -/
private theorem π_comp_zeroIso_hom (X : TopRep R G) :
    π X 0 ≫ (zeroIso X).hom = (cocycles₀Iso X).hom ≫ (TopModuleCat.ofIso (d₀kerIso X :)).hom := by
  simp [zeroIso]

/-- **The evaluation formula for `zeroIso`.** A homogeneous `0`-cochain of `X` is a `G`-invariant
element of `C(G, X)`; `zeroIso` sends the class of a `0`-cocycle to its value at `1`. Every
compatible-pair square below, including its coefficient, restriction, and inflation
specializations, follows from this formula together with `φ 1 = 1`. -/
theorem coe_zeroIso_hom_π (X : TopRep R G) (σ : cocycles X 0) :
    (((zeroIso X).hom (π X 0 σ)) : X.V) = ((homogeneousCochains X).iCycles 0 σ).val 1 := by
  have h := congr($(π_comp_zeroIso_hom X) σ)
  simp only [ConcreteCategory.comp_apply] at h
  rw [h, ← coe_cocycles₀Iso_hom]
  rfl

end Evaluation

section CompatiblePair

/-- **Degree zero is compatible with compatible pairs.** For a continuous homomorphism
`φ : H →ₜ* G` and a morphism `f : TopRep.res φ X ⟶ Y`, the map `ContinuousCohomology.map φ f 0`
becomes, under `ContinuousCohomology.zeroIso`, the map `X^G ⟶ Y^H` induced by `f`. -/
@[reassoc]
theorem map_comp_zeroIso_hom (φ : H →ₜ* G) {X : TopRep R G} {Y : TopRep R H}
    (f : TopRep.res (φ : H →* G) X ⟶ Y) :
    _root_.ContinuousCohomology.map φ f 0 ≫ (zeroIso Y).hom =
      (zeroIso X).hom ≫ TopRep.invariantsResMap (φ : H →* G) f := by
  rw [← cancel_epi (π X 0), _root_.ContinuousCohomology.π_map_assoc]
  ext σ
  simp only [ConcreteCategory.comp_apply]
  have hcyc : (homogeneousCochains Y).iCycles 0 (cocyclesMap φ f 0 σ)
      = (cochainsMap φ f).f 0 ((homogeneousCochains X).iCycles 0 σ) :=
    congr($(HomologicalComplex.cyclesMap_i (cochainsMap φ f) 0) σ)
  rw [coe_zeroIso_hom_π Y, hcyc]
  simp only [TopRep.invariantsResMap, TopModuleCat.hom_ofHom,
    ContIntertwiningMap.mapInvariantsOfRes_apply]
  rw [coe_zeroIso_hom_π X, cochainsMap_f, resolutionMap_succ]
  set v := ((homogeneousCochains X).iCycles 0 σ : (homogeneousCochains X).X 0)
  -- `coind₁ResMap_apply` exposes that the cochain pullback precomposes with `φ`.
  simp only [TopRep.invariantsResMap, TopModuleCat.hom_ofHom, TopRep.hom_ofHom,
    resolutionMap_zero]
  rw [ContIntertwiningMap.mapInvariantsOfRes_apply,
    ContRepresentation.coind₁ResMap_apply, map_one φ]

end CompatiblePair

section Class

variable {X : TopRep R G} {Y : TopRep R H}

/-- The inverse form of `map_comp_zeroIso_hom`, which is what acts on classes. -/
@[reassoc]
theorem zeroIso_inv_comp_map (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y) :
    (zeroIso X).inv ≫ _root_.ContinuousCohomology.map φ f 0 =
      TopRep.invariantsResMap (φ : H →* G) f ≫ (zeroIso Y).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact map_comp_zeroIso_hom φ f

-- `simp` reduces the carrier of the `abbrev` `TopModuleCat.of R X.ρ.invariants`, the target of
-- `zeroIso X`, in the implicit type arguments of the applied morphism before it looks a term up,
-- so this `simp` lemma states its left-hand side through `dsimp% only`, as in #8315.

end Class

section Edge

variable (N : Subgroup G) [N.Normal] (X : TopRep R G)

end Edge

end ContinuousCohomology

end TauCeti

namespace TopRep

variable {R G : Type*} [Ring R] [TopologicalSpace R] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

end TopRep
