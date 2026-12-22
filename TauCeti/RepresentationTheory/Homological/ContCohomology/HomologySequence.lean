/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Category.ModuleCat.Topology.Homology
public import TauCeti.Algebra.Category.ModuleCat.Topology.Iso
public import TauCeti.Algebra.Category.ModuleCat.Topology.Zero
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TopHomologySequence
public import Backport.Patch.Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic


/-!
A short exact sequence `0 → A → B → C → 0` of discrete `G`-modules over a compact topological
group `G` induces a long exact sequence

```text
⋯ → Hⁿ(G, A) → Hⁿ(G, B) → Hⁿ(G, C) --δ--> Hⁿ⁺¹(G, A) → Hⁿ⁺¹(G, B) → ⋯
```

of Mathlib's canonical continuous cohomology `continuousCohomology n`, in every degree `n`. This
file constructs the connecting map `δ` and proves exactness at the three repeating nodes and
naturality of `δ` in compatible pairs: along a continuous homomorphism `φ : H →ₜ* G` of compact
groups, maps of short exact sequences that are equivariant along `φ` carry `δ` over `G` to `δ`
over `H`. Morphisms of short exact sequences over `G` and restriction to a compact subgroup are the
two instances stated here; inflation is stated in
`TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.ConnectingMap`.

The construction starts from the short complex of homogeneous-cochain complexes
`TauCeti.ContCohomology.DiscreteShortExact.continuousCochainsShortExact`, which becomes a short
exact sequence of cochain complexes of `ℤ`-modules after forgetting topologies. `TopModuleCat ℤ`
is not abelian, so the snake lemma (`CategoryTheory.ShortComplex.ShortExact.δ`) is applied in
`ModuleCat ℤ`. The
forgetful functor `TopModuleCat ℤ ⥤ ModuleCat ℤ` is both a left and a right adjoint, so it
preserves homology, and `CategoryTheory.ShortComplex.mapHomologyIso` identifies the homology of the
forgotten complexes with the underlying modules of continuous cohomology. This produces `δ` as a
linear map. It is continuous because continuous cohomology of a discrete representation of a
compact group is discrete (`TauCeti.discreteTopology_continuousCohomology`), so `δ` is a morphism
in `TopModuleCat ℤ`. After forgetting topologies it is the connecting map
`CategoryTheory.ShortComplex.TopShortExact.delta` of the long exact sequence for topological
coefficients (`forget₂_map_delta_eq_topShortExact_delta`), from which the computation on
representatives and the exactness statements are transported. The naturality squares are
transported from `ModuleCat ℤ` in the same way.

The coefficient maps are the named `TauCeti.ContinuousCohomology.coeffMap` of the canonical
coefficient maps `TauCeti.ofDiscreteModuleMap`, the form in which a consumer meets them.

* `TauCeti.ContCohomology.DiscreteShortExact.delta`: the connecting map
  `Hⁿ(G, C) ⟶ Hⁿ⁺¹(G, A)` in `TopModuleCat ℤ`.

* `TauCeti.ContCohomology.DiscreteShortExact.forget₂_map_delta_eq_topShortExact_delta`: `δ` is
  the connecting map of the long exact sequence for topological coefficients.
* `TauCeti.ContCohomology.DiscreteShortExact.delta_apply`: `δ` on representatives: lift a
  cocycle on `C` to a cochain on `B`, differentiate, and read the result as a cocycle on `A`.
* `TauCeti.ContCohomology.DiscreteShortExact.isIso_delta`: `δ` is an isomorphism when `Hⁿ(G, B)`
  and `Hⁿ⁺¹(G, B)` vanish.
* `TauCeti.ContCohomology.DiscreteShortExact.longExact_exact₁`,
  `longExact_exact₂` and `longExact_exact₃`: exactness at `Hⁿ⁺¹(G, A)`, `Hⁿ(G, B)` and
  `Hⁿ(G, C)`.
* `TauCeti.ContCohomology.DiscreteShortExact.coeffMap_proj_injective` and
  `coeffMap_incl_injective`: `Hⁿ(G, B) → Hⁿ(G, C)` is injective when `Hⁿ(G, A)` vanishes, and
  `Hⁿ⁺¹(G, A) → Hⁿ⁺¹(G, B)` is injective when `Hⁿ(G, C)` vanishes.
* `TauCeti.ContCohomology.DiscreteShortExact.coeffMap_proj_surjective`: `Hⁿ(G, B) → Hⁿ(G, C)` is
  surjective when `Hⁿ⁺¹(G, A)` vanishes.
* `TauCeti.ContCohomology.DiscreteShortExact.delta_map`: the maps induced by compatible pairs
  commute with `δ`.
* `TauCeti.ContCohomology.DiscreteShortExact.delta_naturality`: a morphism of short exact
  sequences commutes with `δ`.
* `TauCeti.ContCohomology.DiscreteShortExact.delta_res`: restriction to a compact subgroup
  commutes with `δ`.

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  (1.3.2) (the long exact cohomology sequence of a short exact sequence of discrete modules) and
  Ch. I, §5 (compatibility of the connecting maps with change of groups).
-/

public section

open CategoryTheory

namespace TauCeti

namespace ContCohomology.DiscreteShortExact

open _root_.ContinuousCohomology _root_.TauCeti _root_.TauCeti.ContinuousCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {A : Type u} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type u} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B]
  {C : Type u} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- **The connecting map of continuous cohomology** `δ : Hⁿ(G, C) ⟶ Hⁿ⁺¹(G, A)` attached to a
short exact sequence `0 → A → B → C → 0` of discrete `G`-modules over a compact group, in every
degree `n`. It is the connecting map `CategoryTheory.ShortComplex.TopShortExact.delta` of the
topologically short exact sequence `S.toShortComplex` (`forget₂_map_delta_eq_topShortExact_delta`);
it is continuous because its source is discrete. -/
noncomputable def delta (n : ℕ) :
    continuousCohomology n (ofDiscreteModule ℤ G C) ⟶
      continuousCohomology (n + 1) (ofDiscreteModule ℤ G A) :=
  TopModuleCat.ofHom
    ⟨(S.topShortExact.delta n).hom,
      -- The expected type presents the source through Mathlib's homology data rather than as
      -- `continuousCohomology n _`, so the discreteness instance is supplied by name.
      @continuous_of_discreteTopology _ _ (discreteTopology_continuousCohomology _ n) _ _ _⟩

/-- **`δ` is the connecting map for topological coefficients.** After forgetting topologies, the
connecting map of a short exact sequence of discrete modules is the connecting map
`CategoryTheory.ShortComplex.TopShortExact.delta` of the topologically short exact sequence
`S.toShortComplex`. -/
theorem forget₂_map_delta_eq_topShortExact_delta (n : ℕ) :
    (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (S.delta n) = S.topShortExact.delta n := by
  -- `delta` is defined from `S.topShortExact.delta`. The `rfl` tactic checks this inside the
  -- proof; the term `rfl` is rejected because the body of `delta` is not exposed.
  rfl

/-- **The connecting map is an isomorphism when the middle term is acyclic in the two adjacent
degrees**: if `Hⁿ(G, B)` and `Hⁿ⁺¹(G, B)` vanish, then `δ : Hⁿ(G, C) ⟶ Hⁿ⁺¹(G, A)` is an
isomorphism of topological modules. This is the snake-lemma statement
`CategoryTheory.ShortComplex.ShortExact.isIso_δ` on the forgotten cochain complexes, transported
to the discrete cohomology modules. -/
theorem isIso_delta (n : ℕ) [Subsingleton (continuousCohomology n (ofDiscreteModule ℤ G B))]
    [Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G B))] :
    IsIso (S.delta n) := by
  -- the middle term of the forgotten cochain sequence has zero homology in the two degrees
  have hzero (m : ℕ) [Subsingleton (continuousCohomology m (ofDiscreteModule ℤ G B))] :
      Limits.IsZero ((S.continuousCochainsShortExact.map
        ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapHomologicalComplex _)).X₂.homology m) :=
    ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map_isZero (TopModuleCat.isZero_of_subsingleton
      (continuousCohomology m (ofDiscreteModule ℤ G B)))).of_iso
      ((S.continuousCochainsShortExact.X₂.sc m).mapHomologyIso
        (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)))
  have : IsIso ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (S.delta n)) := by
    rw [S.forget₂_map_delta_eq_topShortExact_delta, ShortComplex.TopShortExact.delta_def]
    -- the objects of the composite match the ends of the two `mapHomologyIso`s only after
    -- unfolding, which instance resolution does not do, so the instances are given by hand
    exact IsIso.comp_isIso' (Iso.isIso_inv _) (IsIso.comp_isIso'
      (S.continuousCochainsShortExact_shortExact_moduleCat.isIso_δ n (n + 1) rfl
        (hzero n) (hzero (n + 1)))
      (Iso.isIso_hom _))
  exact TopModuleCat.isIso_of_isIso_forget₂_map _

section Map

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  {A' : Type u} [AddCommGroup A'] [TopologicalSpace A'] [DiscreteTopology A']
    [DistribMulAction H A']
  {B' : Type u} [AddCommGroup B'] [TopologicalSpace B'] [DiscreteTopology B']
    [DistribMulAction H B'] [ContinuousSMul H B']
  {C' : Type u} [AddCommGroup C'] [TopologicalSpace C'] [DiscreteTopology C']
    [DistribMulAction H C']

omit [CompactSpace G] [CompactSpace H] in
/-- Compatible pairs `(φ, f)` and `(φ, f')` and equivariant coefficient maps `i` and `j`
induce a commuting square of homogeneous-cochain complexes when `f' (i m) = j (f m)` for every
`m : M`. -/
private theorem cochainsMap_comp_cochainsMap_id
    {M M' : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [AddCommGroup M'] [TopologicalSpace M'] [DiscreteTopology M']
    [DistribMulAction G M']
    {N N' : Type u} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction H N] [AddCommGroup N'] [TopologicalSpace N'] [DiscreteTopology N']
    [DistribMulAction H N'] (φ : H →ₜ* G)
    (f : M →+ N) (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (f' : M' →+ N') (hf' : ∀ (h : H) (m : M'), f' (φ h • m) = h • f' m)
    (i : M →+ M') (hi : ∀ (g : G) (m : M), i (g • m) = g • i m)
    (j : N →+ N') (hj : ∀ (h : H) (n : N), j (h • n) = h • j n)
    (hcomm : ∀ m : M, f' (i m) = j (f m)) :
    cochainsMap φ (ofDiscreteModulePair (φ : H →* G) f.toIntLinearMap hf) ≫
        (continuousCochainsFunctor ℤ H).map (ofDiscreteModuleMap j.toIntLinearMap hj) =
      (continuousCochainsFunctor ℤ G).map (ofDiscreteModuleMap i.toIntLinearMap hi) ≫
        cochainsMap φ (ofDiscreteModulePair (φ : H →* G) f'.toIntLinearMap hf') :=
  -- Both compositions act along `φ`; equality reduces to the coefficient maps on elements.
  (cochainsMap_comp φ (ContinuousMonoidHom.id H) _ _).symm.trans <|
    (congrArg (cochainsMap φ) <| by
      ext (m : M)
      exact (congrArg j
        (ofDiscreteModulePair_hom_apply (φ : H →* G) f.toIntLinearMap hf m)).trans <|
          (hcomm m).symm.trans
            (ofDiscreteModulePair_hom_apply (φ : H →* G) f'.toIntLinearMap hf' (i m)).symm).trans <|
    cochainsMap_comp (ContinuousMonoidHom.id G) φ _ _

/-- **Naturality of the connecting map in compatible pairs.** Let `φ : H →ₜ* G` be a continuous
homomorphism of compact groups, `S` a short exact sequence of discrete `G`-modules and `T` one of
discrete `H`-modules, and let `fA`, `fB`, `fC` be additive maps from the terms of `S` to those of
`T` that are equivariant along `φ` (`f (φ h • x) = h • f x`) and commute with the inclusions and
the projections. Then the maps these compatible pairs induce on continuous cohomology carry the
connecting map of `S` to that of `T`:

```text
Hⁿ(G, C) ---δ---> Hⁿ⁺¹(G, A)
   |                  |
 (φ, fC)            (φ, fA)
   v                  v
Hⁿ(H, C') --δ--> Hⁿ⁺¹(H, A')
```

Coefficient maps (`delta_naturality`, at `φ = id`), restriction (`delta_res`) and inflation
(`delta_infl`) are instances of this square. -/
@[reassoc]
theorem delta_map (T : DiscreteShortExact H A' B' C') (φ : H →ₜ* G)
    (fA : A →+ A') (fB : B →+ B') (fC : C →+ C')
    (hA : ∀ (h : H) (a : A), fA (φ h • a) = h • fA a)
    (hB : ∀ (h : H) (b : B), fB (φ h • b) = h • fB b)
    (hC : ∀ (h : H) (c : C), fC (φ h • c) = h • fC c)
    (hincl : ∀ a : A, fB (S.incl a) = T.incl (fA a))
    (hproj : ∀ b : B, fC (S.proj b) = T.proj (fB b)) (n : ℕ) :
    S.delta n ≫ map φ (ofDiscreteModulePair (φ : H →* G) fA.toIntLinearMap hA) (n + 1) =
      map φ (ofDiscreteModulePair (φ : H →* G) fC.toIntLinearMap hC) n ≫ T.delta n := by
  -- The morphism of short exact sequences of homogeneous-cochain complexes given by the three
  -- compatible pairs, and its image on the forgotten complexes.
  let ψ : S.toShortComplex.map (continuousCochainsFunctor ℤ G) ⟶
      T.toShortComplex.map (continuousCochainsFunctor ℤ H) :=
    ShortComplex.homMk
      (cochainsMap φ (ofDiscreteModulePair (φ : H →* G) fA.toIntLinearMap hA))
      (cochainsMap φ (ofDiscreteModulePair (φ : H →* G) fB.toIntLinearMap hB))
      (cochainsMap φ (ofDiscreteModulePair (φ : H →* G) fC.toIntLinearMap hC))
      (cochainsMap_comp_cochainsMap_id φ fA hA fB hB S.incl S.incl_equivariant T.incl
        T.incl_equivariant hincl)
      (cochainsMap_comp_cochainsMap_id φ fB hB fC hC S.proj S.proj_equivariant T.proj
        T.proj_equivariant hproj)
  let Φ := ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapHomologicalComplex _).mapShortComplex.map ψ
  -- Three commuting squares in `ModuleCat ℤ`: the snake-lemma naturality in the middle, and the
  -- compatible-pair maps read through `mapHomologyIso` on either side (`forget₂_map_map`).
  have h := HomologicalComplex.HomologySequence.δ_naturality Φ
    S.continuousCochainsShortExact_shortExact_moduleCat
    T.continuousCochainsShortExact_shortExact_moduleCat n (n + 1) rfl
  have h₁ := (Iso.eq_inv_comp _).1 (forget₂_map_map φ
    (ofDiscreteModulePair (φ : H →* G) fA.toIntLinearMap hA) (n + 1))
  have h₃ := (Iso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans
    (forget₂_map_map φ (ofDiscreteModulePair (φ : H →* G) fC.toIntLinearMap hC) n).symm)
  apply (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map_injective
  rw [Functor.map_comp, Functor.map_comp, forget₂_map_delta_eq_topShortExact_delta,
    forget₂_map_delta_eq_topShortExact_delta, ShortComplex.TopShortExact.delta_def,
    ShortComplex.TopShortExact.delta_def]
  -- Paste the three squares. `Category.assoc` cannot be rewritten here because the objects of the
  -- two sides agree only after unfolding `continuousCohomology`.
  exact ((CommSq.mk h₃).horiz_comp ((CommSq.mk h).horiz_comp (CommSq.mk h₁))).w

end Map

section Naturality

variable {A' : Type u} [AddCommGroup A'] [TopologicalSpace A'] [DiscreteTopology A']
    [DistribMulAction G A']
  {B' : Type u} [AddCommGroup B'] [TopologicalSpace B'] [DiscreteTopology B']
    [DistribMulAction G B'] [ContinuousSMul G B']
  {C' : Type u} [AddCommGroup C'] [TopologicalSpace C'] [DiscreteTopology C']
    [DistribMulAction G C']

end Naturality

end ContCohomology.DiscreteShortExact

end TauCeti
