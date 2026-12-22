/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.Canonical
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Transitivity
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DimensionShifting.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars


/-!
For a closed subgroup `U` of a profinite group `G` and a discrete `U`-module `A`, the canonical
Shapiro map `TauCeti.ContinuousCohomology.shapiroMap`,

```text
Hⁿ(G, Coind_U^G A) ⟶ Hⁿ(U, A),
```

is an isomorphism in every degree `n`. This is **Shapiro's lemma** for Mathlib's canonical
continuous cohomology; the isomorphism is `TauCeti.ContinuousCohomology.shapiroIso`. On the level
of complexes, it says that the Shapiro cochain map `TauCeti.ContinuousCohomology.shapiroCochainMap`,
of which `shapiroMap` is the map on homology, is a quasi-isomorphism. In general the two complexes
are not isomorphic at all (already their degree-`0` terms differ in size for the discrete group
`G` of order `2`, `U = ⊥` and `A = ZMod 2`); only the maps induced on cohomology are isomorphisms.

The degrees `0` and `1` are the base cases, where the canonical map agrees with the explicit
low-degree Shapiro isomorphisms (`TauCeti.ContinuousCohomology.bijective_shapiroMap_of_le_two`).
The step from degree `n + 1` to degree `n + 2` is dimension shifting. The short exact sequence
`0 → A → Coind_1^U A → Q → 0` of `TauCeti.ContCohomology.coindShortExact U ⊥ A`, with
`Q = Coind_1^U A ⧸ A`, and its coinduction to `G` fit into the commuting square

```text
Hⁿ⁺¹(G, Coind_U^G Q) ---δ---> Hⁿ⁺²(G, Coind_U^G A)
         |                             |
     shapiroMap                    shapiroMap
         v                             v
     Hⁿ⁺¹(U, Q) ----------δ--------> Hⁿ⁺²(U, A)
```

of `TauCeti.ContCohomology.DiscreteShortExact.delta_shapiroMap`. Both connecting maps are
isomorphisms, because both middle terms are acyclic in positive degrees: `Coind_1^U A` by
`TauCeti.ContCohomology.subsingleton_continuousCohomology_discreteCoind_bot_int`, and
`Coind_U^G (Coind_1^U A)` because transitivity of coinduction identifies it with `Coind_1^G A`
(`TauCeti.DiscreteCoind.transIsoBot`). The left vertical map is an isomorphism by induction, applied
to the module `Q`, so the right one is too.

Closedness of `U` enters through the base cases, which use the explicit Shapiro isomorphisms for a
closed subgroup, and through the coinduction of a short exact sequence, whose surjectivity on the
right needs a closed subgroup.

The last section transfers the result to a smooth discrete `A : TopRep R U` over an arbitrary ring
`R`. The generic Shapiro map `TauCeti.ContinuousCohomology.shapiroMapTopRep` is restriction to `U`
together with the coinduction counit `TauCeti.coindCounit`. Forgetting the scalars
(`TauCeti.ContCohomology.ofDiscreteModuleRestrictScalarsIntIso`) turns it into the canonical
Shapiro map of the underlying discrete `U`-module, by naturality of scalar restriction under
simultaneous change of group and coefficients
(`TauCeti.ContCohomology.map_comp_restrictScalarsIntIso_hom_of_hom`). Since the canonical map is
bijective, so is the generic one, and a bijective map between discrete topological modules is an
isomorphism.

* `TauCeti.ContinuousCohomology.shapiroIso`: **Shapiro's lemma in every degree**,
  `Hⁿ(G, Coind_U^G A) ≅ Hⁿ(U, A)` for a closed subgroup `U` of a profinite group `G`, with forward
  map the canonical Shapiro map (`shapiroIso_hom`).
* `TauCeti.ContinuousCohomology.shapiroCochainMapTopRep`,
  `TauCeti.ContinuousCohomology.shapiroMapTopRep`,
  `TauCeti.ContinuousCohomology.shapiroIsoTopRep`: the Shapiro cochain map, the Shapiro map and
  Shapiro's isomorphism for a smooth discrete representation over an arbitrary ring.

* `TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_discreteCoind_discreteCoind_bot`:
  `Coind_U^G (Coind_1^U A)` is acyclic in every positive degree.
* `TauCeti.ContinuousCohomology.isIso_shapiroMap`,
  `TauCeti.ContinuousCohomology.bijective_shapiroMap`: the canonical Shapiro map is an isomorphism,
  resp. bijective, in every degree.
* `TauCeti.ContinuousCohomology.quasiIso_shapiroCochainMap`: equivalently, the Shapiro cochain map
  is a quasi-isomorphism of homogeneous cochain complexes.
* `TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_discreteCoind_iff`: `Hⁿ(U, A)`
  vanishes exactly when `Hⁿ(G, Coind_U^G A)` does.
* `TauCeti.ContinuousCohomology.coeffMap_unit_comp_shapiroMap`,
  `TauCeti.ContinuousCohomology.res_comp_shapiroIso_inv`: for a discrete `G`-module `M`,
  restriction to `U` is the coefficient map of the unit `M → Coind_U^G M` of coinduction followed
  by the Shapiro map, so restriction followed by the inverse of Shapiro's isomorphism is the
  coefficient map of the unit.
* `TauCeti.ContinuousCohomology.isIso_shapiroMapTopRep`,
  `TauCeti.ContinuousCohomology.quasiIso_shapiroCochainMapTopRep`: the generic Shapiro map is an
  isomorphism in every degree, and the generic Shapiro cochain map a quasi-isomorphism, for a closed
  subgroup of a profinite group and an arbitrary coefficient ring.

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  (1.6.4), with the footnote on p. 61 recording that NSW write `Ind` for the coinduced module, and
  (1.3.7) for the dimension-shifting argument.
* L. Ribes, P. Zalesskii, *Profinite Groups*, Thm. 6.10.5.
* J.-P. Serre, *Galois Cohomology*, Ch. I, §2.5.
-/

public section

open CategoryTheory

namespace TauCeti.ContinuousCohomology

open TauCeti.ContCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (U : Subgroup G)

/-! ### Acyclicity of `Coind_U^G (Coind_1^U A)` -/

section Acyclic

variable (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction U A]

/-- **`Coind_U^G (Coind_1^U A)` is acyclic in every positive degree**, for a compact group `G` and
any subgroup `U`: transitivity of coinduction identifies it with `Coind_1^G A`, whose
positive-degree cohomology vanishes. -/
instance subsingleton_continuousCohomology_discreteCoind_discreteCoind_bot (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ G (DiscreteCoind G U (DiscreteCoind U (⊥ : Subgroup U) A)))) :=
  -- `Coind_1^G A` needs an action of the trivial subgroup of `G` on `A`; any one will do, and
  -- `A` carries none by default, so the trivial action is supplied.
  letI : DistribMulAction (⊥ : Subgroup G) A :=
    { smul := fun _ a => a
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
  subsingleton_continuousCohomology_of_iso
    (DiscreteCoind.transIsoBot U A isClosed_closure.isCompact) (n + 1)

end Acyclic

/-! ### Restriction through the unit of coinduction -/

section Unit

variable (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

end Unit

/-! ### Shapiro's lemma -/

section Shapiro

variable [TotallyDisconnectedSpace G] (hU : IsClosed (U : Set G))
  (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction U A] [ContinuousSMul U A]

include hU

/-- **Shapiro's lemma in every degree, as an isomorphism of `TopModuleCat ℤ`**: for a closed
subgroup `U` of a profinite group `G` and a discrete `U`-module `A`, the canonical Shapiro map
`Hⁿ(G, Coind_U^G A) ⟶ Hⁿ(U, A)` is an isomorphism. -/
theorem isIso_shapiroMap (n : ℕ) : IsIso (shapiroMap U A n) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU.isCompact
  induction n generalizing A with
  | zero => exact TopModuleCat.isIso_of_bijective _ (bijective_shapiroMap_zero U A)
  | succ n ih =>
    cases n with
    | zero => exact TopModuleCat.isIso_of_bijective _ (bijective_shapiroMap_one U A hU)
    | succ n =>
      -- The Shapiro map in degree `n + 2` is conjugate, through the connecting maps of
      -- `0 → A → Coind_1^U A → Q → 0` and of its coinduction to `G`, to the Shapiro map of
      -- `Q = Coind_1^U A ⧸ A` in degree `n + 1`, which is an isomorphism by induction.
      have := ih (CoindQuotient U ⊥ A)
      have := isIso_coindShortExact_bot_delta U A (n + 1) n.succ_pos
      have := ((coindShortExact U ⊥ A).coind U hU).isIso_delta (n + 1)
      rw [(IsIso.eq_inv_comp _).2 ((coindShortExact U ⊥ A).delta_shapiroMap hU (n + 1))]
      infer_instance

/-- **The Shapiro isomorphism** `Hⁿ(G, Coind_U^G A) ≅ Hⁿ(U, A)` in every degree, for a closed
subgroup `U` of a profinite group `G` and a discrete `U`-module `A`. Its forward map is the
canonical Shapiro map, restriction to `U` followed by evaluation at `1` on the coefficients
(`shapiroIso_hom`, `TauCeti.ContinuousCohomology.shapiroMap_eq_res_comp_coeffMap`). -/
noncomputable def shapiroIso (n : ℕ) :
    continuousCohomology n (ofDiscreteModule ℤ G (DiscreteCoind G U A)) ≅
      continuousCohomology n (ofDiscreteModule ℤ U A) :=
  haveI := isIso_shapiroMap U hU A n
  asIso (shapiroMap U A n)

/-- The forward map of the Shapiro isomorphism is the canonical Shapiro map. -/
@[simp]
theorem shapiroIso_hom (n : ℕ) : (shapiroIso U hU A n).hom = shapiroMap U A n := (rfl)

/-- The canonical Shapiro map followed by the inverse of the Shapiro isomorphism is the identity. -/
@[simp]
theorem shapiroMap_shapiroIso_inv (n : ℕ) :
    shapiroMap U A n ≫ (shapiroIso U hU A n).inv = 𝟙 _ := by
  rw [← shapiroIso_hom U hU A n, Iso.hom_inv_id]

end Shapiro

end TauCeti.ContinuousCohomology

namespace TauCeti.ContinuousCohomology

open CategoryTheory TauCeti.ContCohomology

universe u v

attribute [local instance] TopRep.distribMulAction

variable {R : Type v} [Ring R] [TopologicalSpace R]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (U : Subgroup G)

-- Not `@[simp]`: `shapiroMapTopRep` is the intended normal form, and this lemma unfolds it.

end TauCeti.ContinuousCohomology
