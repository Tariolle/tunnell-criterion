/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Backport.Patch.Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree


/-!
For a group `G` carrying the *discrete* topology every continuity condition in the explicit
low-degree complex of continuous cochains is vacuous, so that complex is literally Mathlib's
complex of inhomogeneous cochains of the representation `Rep.ofDistribMulAction ℤ G M`. This file
proves that, degree by degree, and concludes with the three additive isomorphisms

```text
H⁰(G, M) ≃+ H⁰_grp(G, M),   H¹(G, M) ≃+ H¹_grp(G, M),   H²(G, M) ≃+ H²_grp(G, M).
```

* `TauCeti.ContCohomology.explicitH0IsoGroupCohomology`,
  `TauCeti.ContCohomology.explicitH1IsoGroupCohomology` and
  `TauCeti.ContCohomology.explicitH2IsoGroupCohomology`: the three comparison isomorphisms.
* `TauCeti.ContCohomology.explicitH1AddEquivGroupCohomology` and
  `TauCeti.ContCohomology.explicitH2AddEquivGroupCohomology`: the same comparison for a
  representation `B : Rep k H` over any coefficient ring, along a group isomorphism `G ≃* H` and an
  equivariant additive isomorphism `M ≃+ B`; the comparisons in degrees `1` and `2` are their
  instances along the identities.
* `TauCeti.ContCohomology.H0AddEquivInvariants`,
  `TauCeti.ContCohomology.Z1AddEquivCocycles₁` and
  `TauCeti.ContCohomology.Z2AddEquivCocycles₂`: the underlying identifications of the numerators,
  which is where the mathematical content sits; the two isomorphisms in degrees `1` and `2` are
  the induced maps on the subquotients, and in degree `0` there is no denominator to divide by.

Degree `0` needs no topological hypothesis whatever, and degree `1` needs discreteness only for
the cocycles: `B¹` is the image of *all* of `M`, so it never sees a continuity condition. It is
degree `2` where discreteness enters the denominator, `B²` being the image of the continuous
`1`-cochains.

* `TauCeti.ContCohomology.C1_eq_top` and `TauCeti.ContCohomology.C2_eq_top`: over a discrete group
  every cochain is continuous.
* `TauCeti.ContCohomology.d0_apply_eq_d₀₁_hom_apply` and its degree-`1` and degree-`2`
  counterparts: the explicit differentials are Mathlib's, on the nose.
* `TauCeti.ContCohomology.mem_cocycles₁_iff_mem_Z1`,
  `TauCeti.ContCohomology.mem_coboundaries₁_iff_mem_B1` and their degree-`2` and degree-`0`
  counterparts: the dictionary between the two sets of cocycles and coboundaries.

The universes are pinned by the pin and not by the mathematics. Mathlib's low-degree
`groupCohomology` comparison API forces the group and coefficient module into `Type 0` when the
coefficient ring is `ℤ`. Thus the three final comparison isomorphisms carry `G M : Type`, while the
differentials, membership dictionaries, and numerator equivalences keep every universe not
constrained by Mathlib's representation API arbitrary. `C1_eq_top` and `C2_eq_top` mention nothing
of Mathlib's theory and are fully polymorphic, and so are `G` and `M` in the comparisons along a
compatible pair, where only `k` and `H` share a universe. When the pin drops these restrictions the
binders here can simply be widened.

The isomorphisms are built as `AddEquiv`s and not as isomorphisms in `ModuleCat ℤ`. The explicit
`H¹` and `H²` are bare additive groups by construction, their inherited quotient topology being the
wrong one; `TauCeti.ContCohomology.DiscreteH1` and `DiscreteH2` are the carriers used when a
topology is wanted, and the comparison with the *canonical* continuous cohomology is where that
choice matters. Against `groupCohomology` there is no topology on either side, so an additive
isomorphism is the whole statement.

`Rep.ofDistribMulAction ℤ G M` is Mathlib's translation of an unbundled `DistribMulAction` into
`Rep ℤ G`; the `ℤ`-linearity of the comparison is automatic and is not restated, because the
explicit complex is a complex of additive groups. Mathlib's `cocyclesOfIsCocycle₁`,
`isCocycle₁_of_mem_cocycles₁` and their siblings prove the same dictionary as the four membership
lemmas here, but they are stated for `{k G A : Type u}` — all three in one universe — so they are
not reused; the proofs below go through `groupCohomology.mem_cocycles₁_iff` and
`mem_cocycles₂_iff`, which carry no such constraint.

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. I, §2: the
  cohomology of a profinite group is computed by the complex of continuous cochains, which for a
  discrete group is the abstract inhomogeneous complex.
-/

public section

namespace TauCeti.ContCohomology

universe u v w

open CategoryTheory _root_.groupCohomology

section Differentials

variable (G : Type) [Group G] (M : Type v) [AddCommGroup M] [DistribMulAction G M]

/- `Rep.ofDistribMulAction ℤ G M` has carrier definitionally equal to `M`, and its action is
definitionally the original `G`-action. The comparison proofs below use those definitional
identifications; the named Mathlib formulas record the two sides being identified. -/

end Differentials

section DictionaryDegree0

variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]

/-- Degree `0`: the invariants of the induced representation are the explicit `H⁰ = M^G`. -/
@[simp]
theorem mem_invariants_iff_mem_H0 (m : M) :
    m ∈ (Rep.ofDistribMulAction ℤ G M).ρ.invariants ↔ m ∈ H0 G M :=
  ⟨fun h => (FixedPoints.mem_addSubgroup G M m).2 fun g => h g,
    fun h g => (FixedPoints.mem_addSubgroup G M m).1 h g⟩

end DictionaryDegree0

section DictionaryPositiveDegree

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M]

/-- Degree `1`, cocycles: over a discrete group the continuity half of `Z¹` is free, so the
continuous `1`-cocycles are Mathlib's `1`-cocycles. -/
@[simp]
theorem mem_cocycles₁_iff_mem_Z1 (f : G → M) :
    f ∈ cocycles₁ (Rep.ofDistribMulAction ℤ G M) ↔ f ∈ Z1 G M :=
  ⟨fun h => mem_Z1_iff.2 ⟨continuous_of_discreteTopology,
      fun g h' => (mem_cocycles₁_iff (A := Rep.ofDistribMulAction ℤ G M) f).1 h g h'⟩,
    fun h => (mem_cocycles₁_iff (A := Rep.ofDistribMulAction ℤ G M) f).2
      fun g h' => (mem_Z1_iff.1 h).2 g h'⟩

/-- Degree `2`, cocycles: as in degree `1`, over a discrete group the continuity half of `Z²` is
free, `G × G` being discrete as well. -/
@[simp]
theorem mem_cocycles₂_iff_mem_Z2 (f : G × G → M) :
    f ∈ cocycles₂ (Rep.ofDistribMulAction ℤ G M) ↔ f ∈ Z2 G M :=
  ⟨fun h => mem_Z2_iff.2 ⟨continuous_of_discreteTopology,
      fun g h' j => (mem_cocycles₂_iff (A := Rep.ofDistribMulAction ℤ G M) f).1 h g h' j⟩,
    fun h => (mem_cocycles₂_iff (A := Rep.ofDistribMulAction ℤ G M) f).2
      fun g h' j => (mem_Z2_iff.1 h).2 g h' j⟩

end DictionaryPositiveDegree

section NumeratorDegree0

/-! Degree `0` is the one degree where the comparison needs no hypothesis on the topology at all:
both sides are the invariants, and continuity constrains no `0`-cochain. -/

variable (G : Type u) [Group G] (M : Type v) [AddCommGroup M] [DistribMulAction G M]

/-- Degree `0`, on the carriers: the explicit `H⁰(G, M) = M^G` is the submodule of invariants of
the induced representation. -/
def H0AddEquivInvariants : H0 G M ≃+ (Rep.ofDistribMulAction ℤ G M).ρ.invariants where
  toFun m := ⟨m.val, (mem_invariants_iff_mem_H0 m.val).2 m.property⟩
  invFun m := ⟨m.val, (mem_invariants_iff_mem_H0 (G := G) (M := M) m.val).1 m.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

end NumeratorDegree0

section ComparisonDegree0

variable (G : Type) [Group G] (M : Type) [AddCommGroup M] [DistribMulAction G M]

/-- **Degree 0 against Mathlib's discrete group cohomology.** The explicit `H⁰(G, M)` is Mathlib's
`H⁰` of the representation attached to the action. -/
noncomputable def explicitH0IsoGroupCohomology :
    H0 G M ≃+ groupCohomology (Rep.ofDistribMulAction ℤ G M) 0 :=
  (H0AddEquivInvariants G M).trans
    (groupCohomology.H0Iso (Rep.ofDistribMulAction ℤ G M)).toLinearEquiv.symm.toAddEquiv

end ComparisonDegree0

section CompatiblePair

/-! ### Along a compatible pair, over any coefficient ring

A module met in practice is usually a representation `B : Rep k H` over a larger coefficient ring
`k`, of a group `H` that is only isomorphic to `G`, on a carrier that is only isomorphic to `M`.
Along a group isomorphism `φ : G ≃* H` and an additive isomorphism `ψ : M ≃+ B` intertwining the two
actions, the explicit `H¹` and `H²` of `M` are those of `B`. The coefficient ring plays no role: a
cocycle of `B` over `k` is the same function as a cocycle of its underlying additive group.

Mathlib's `groupCohomology.mapIso` transports along a group isomorphism and a `k`-linear
isomorphism of representations over one coefficient ring; here `M` is only an additive group, so
the comparison is built on cocycles directly. The identities `φ = .refl G`, `ψ = .refl M` give
`explicitH1IsoGroupCohomology` and `explicitH2IsoGroupCohomology` below. -/

variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  {k H : Type w} [CommRing k] [Group H] {B : Rep k H}
  (φ : G ≃* H) (ψ : M ≃+ B) (hψ : ∀ (g : G) (m : M), ψ (g • m) = B.ρ (φ g) (ψ m))

include hψ in
/-- `ψ` intertwines the actions of `φ.symm h` on `M` and of `h` on `B`. -/
private theorem apply_symm_smul (h : H) (m : M) : ψ (φ.symm h • m) = B.ρ h (ψ m) := by
  rw [hψ, φ.apply_symm_apply]

section CompatiblePairDegree1

/-- A `1`-cochain of `G` in `M`, read as a `1`-cochain of `H` in `B`. -/
private def transport₁ (f : G → M) : H → B := fun h ↦ ψ (f (φ.symm h))


include hψ in
private theorem transport₁_mem_cocycles₁_iff (f : G → M) :
    transport₁ φ ψ f ∈ cocycles₁ B ↔ groupCohomology.IsCocycle₁ f := by
  rw [mem_cocycles₁_iff]
  constructor
  · intro hf g g'
    have := hf (φ g) (φ g')
    simp only [transport₁, ← map_mul, φ.symm_apply_apply] at this
    rw [← hψ, ← map_add] at this
    exact ψ.injective this
  · intro hf h h'
    simp only [transport₁, map_mul, hf (φ.symm h) (φ.symm h'), map_add,
      apply_symm_smul φ ψ hψ]

variable [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousSMul G M]

include hψ in
private theorem transport₁_mem_coboundaries₁_iff (f : G → M) :
    transport₁ φ ψ f ∈ coboundaries₁ B ↔ f ∈ B1 G M := by
  rw [mem_B1_iff, coboundaries₁, LinearMap.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨ψ.symm x, fun g ↦ ψ.injective ?_⟩
    have := congrFun hx (φ g)
    rw [d₀₁_hom_apply] at this
    simpa [transport₁, map_sub, hψ] using this
  · rintro ⟨x, hx⟩
    refine ⟨ψ x, funext fun h ↦ ?_⟩
    rw [d₀₁_hom_apply, transport₁, ← hx, map_sub, apply_symm_smul φ ψ hψ]

/-- **Explicit `H¹` against `groupCohomology` along a compatible pair.** For a discrete group `G`,
a group isomorphism `φ : G ≃* H` and an additive isomorphism `ψ : M ≃+ B` onto a
`k`-representation of `H` intertwining the actions, the explicit `H¹(G, M)` is `H¹(H, B)`. The
class of a cocycle `z` goes to the class of `h ↦ ψ (z (φ⁻¹ h))`. -/
noncomputable def explicitH1AddEquivGroupCohomology : H1 G M ≃+ groupCohomology B 1 := by
  let c : Z1 G M →+ cocycles₁ B :=
    { toFun z := ⟨transport₁ φ ψ z, (transport₁_mem_cocycles₁_iff φ ψ hψ z).2
        (mem_Z1_iff.1 z.property).2⟩
      map_zero' := Subtype.ext (funext fun _ ↦ map_zero ψ)
      map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add ψ _ _) }
  let f := (H1π B).hom.toAddMonoidHom.comp c
  have hf : Function.Surjective f := fun y ↦ by
    induction y using H1_induction_on with
    | h x =>
      let z : G → M := fun g ↦ ψ.symm (x (φ g))
      have hz : transport₁ φ ψ z = x := funext fun h ↦ by simp [transport₁, z]
      have hzc : groupCohomology.IsCocycle₁ z :=
        (transport₁_mem_cocycles₁_iff φ ψ hψ z).1 (hz ▸ x.property)
      exact ⟨⟨z, mem_Z1_iff.2 ⟨continuous_of_discreteTopology, hzc⟩⟩,
        congrArg (H1π B) (Subtype.ext hz)⟩
  have hker : (B1 G M).addSubgroupOf (Z1 G M) = f.ker := by
    ext z
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
    exact ((transport₁_mem_coboundaries₁_iff φ ψ hψ z).symm.trans
      (H1π_eq_zero_iff (c z)).symm)
  exact QuotientAddGroup.liftEquiv _ hf hker

end CompatiblePairDegree1

section CompatiblePairDegree2

/-- A `2`-cochain of `G` in `M`, read as a `2`-cochain of `H` in `B`. -/
private def transport₂ (f : G × G → M) : H × H → B := fun h ↦ ψ (f (φ.symm h.1, φ.symm h.2))

include hψ in
/-- Transport along an action-compatible group and additive equivalence preserves the
`2`-cocycle condition. -/
theorem mem_cocycles₂_iff_of_equiv (f : G × G → M) :
    (fun h : H × H ↦ ψ (f (φ.symm h.1, φ.symm h.2))) ∈ cocycles₂ B ↔
      groupCohomology.IsCocycle₂ f := by
  rw [mem_cocycles₂_iff]
  constructor
  · intro hf g g' g''
    have := hf (φ g) (φ g') (φ g'')
    simp only [← map_mul, φ.symm_apply_apply] at this
    rw [← hψ, ← map_add, ← map_add] at this
    exact ψ.injective this
  · intro hf h h' h''
    simp only [map_mul, ← map_add, hf (φ.symm h) (φ.symm h') (φ.symm h'')]
    exact (map_add ψ _ _).trans (congrArg (· + _) (apply_symm_smul φ ψ hψ _ _))

variable [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace M] [IsTopologicalAddGroup M]

include hψ in
private theorem transport₂_mem_coboundaries₂_iff (f : G × G → M) :
    transport₂ φ ψ f ∈ coboundaries₂ B ↔ f ∈ B2 G M := by
  rw [mem_B2_iff', coboundaries₂, LinearMap.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun g ↦ ψ.symm (x (φ g)), continuous_of_discreteTopology, fun g g' ↦ ψ.injective ?_⟩
    have := congrFun hx (φ g, φ g')
    rw [d₁₂_hom_apply] at this
    simpa [transport₂, map_sub, map_add, hψ] using this
  · rintro ⟨x, -, hx⟩
    refine ⟨transport₁ φ ψ x, funext fun h ↦ ?_⟩
    rw [d₁₂_hom_apply, transport₂, ← hx, map_add, map_sub, apply_symm_smul φ ψ hψ]
    simp [transport₁]

variable [ContinuousSMul G M]

/-- **Explicit `H²` against `groupCohomology` along a compatible pair.** For a discrete group `G`,
a group isomorphism `φ : G ≃* H` and an additive isomorphism `ψ : M ≃+ B` onto a
`k`-representation of `H` intertwining the actions, the explicit `H²(G, M)` is `H²(H, B)`. The
class of a cocycle `z` goes to the class of `(h, h') ↦ ψ (z (φ⁻¹ h, φ⁻¹ h'))`. -/
noncomputable def explicitH2AddEquivGroupCohomology : H2 G M ≃+ groupCohomology B 2 := by
  let c : Z2 G M →+ cocycles₂ B :=
    { toFun z := ⟨transport₂ φ ψ z, (mem_cocycles₂_iff_of_equiv φ ψ hψ z).2
        (mem_Z2_iff.1 z.property).2⟩
      map_zero' := Subtype.ext (funext fun _ ↦ map_zero ψ)
      map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add ψ _ _) }
  let f := (H2π B).hom.toAddMonoidHom.comp c
  have hf : Function.Surjective f := fun y ↦ by
    induction y using H2_induction_on with
    | h x =>
      let z : G × G → M := fun g ↦ ψ.symm (x (φ g.1, φ g.2))
      have hz : (fun h : H × H ↦ ψ (z (φ.symm h.1, φ.symm h.2))) = x :=
        funext fun h ↦ by simp [z]
      have hzc : groupCohomology.IsCocycle₂ z :=
        (mem_cocycles₂_iff_of_equiv φ ψ hψ z).1 (hz ▸ x.property)
      exact ⟨⟨z, mem_Z2_iff.2 ⟨continuous_of_discreteTopology, hzc⟩⟩,
        congrArg (H2π B) (Subtype.ext hz)⟩
  have hker : (B2 G M).addSubgroupOf (Z2 G M) = f.ker := by
    ext z
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
    exact ((transport₂_mem_coboundaries₂_iff φ ψ hψ z).symm.trans
      (H2π_eq_zero_iff (c z)).symm)
  exact QuotientAddGroup.liftEquiv _ hf hker

end CompatiblePairDegree2

end CompatiblePair

section NumeratorDegree1

variable (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M]

/-- Degree `1`, on the numerators: the continuous `1`-cocycles are Mathlib's `1`-cocycles. -/
def Z1AddEquivCocycles₁ : Z1 G M ≃+ cocycles₁ (Rep.ofDistribMulAction ℤ G M) where
  toFun z := ⟨z.val, (mem_cocycles₁_iff_mem_Z1 z.val).2 z.property⟩
  invFun c := ⟨c.val, (mem_cocycles₁_iff_mem_Z1 (G := G) (M := M) c.val).1 c.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

end NumeratorDegree1

section ComparisonDegree1

variable (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]
  (M : Type) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M]

variable [ContinuousSMul G M]

/-- **Degree 1 against Mathlib's discrete group cohomology.** Every continuity condition is vacuous
for a discrete group, so this identifies subquotients of the same function space. It is
`explicitH1AddEquivGroupCohomology` along the identities. -/
noncomputable def explicitH1IsoGroupCohomology :
    H1 G M ≃+ groupCohomology (Rep.ofDistribMulAction ℤ G M) 1 :=
  explicitH1AddEquivGroupCohomology (.refl G) (.refl M) fun _ _ ↦ rfl

-- `simp` reduces the carrier `ModuleCat.of ℤ (cocycles₁ _)` of the source of `H1π` in implicit
-- type arguments before it looks a term up, so the left-hand side is stated through
-- `dsimp% only`, as in #8315.

end ComparisonDegree1

section NumeratorDegree2

variable (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M]

/-- Degree `2`, on the numerators: the continuous `2`-cocycles are Mathlib's `2`-cocycles. -/
def Z2AddEquivCocycles₂ : Z2 G M ≃+ cocycles₂ (Rep.ofDistribMulAction ℤ G M) where
  toFun z := ⟨z.val, (mem_cocycles₂_iff_mem_Z2 z.val).2 z.property⟩
  invFun c := ⟨c.val, (mem_cocycles₂_iff_mem_Z2 (G := G) (M := M) c.val).1 c.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- `Z2AddEquivCocycles₂` does not change the underlying function `G × G → M` of a cocycle. -/
@[simp]
theorem Z2AddEquivCocycles₂_coe (z : Z2 G M) :
    ⇑(Z2AddEquivCocycles₂ G M z) = (z : G × G → M) := (rfl)

/-- The inverse of `Z2AddEquivCocycles₂` does not change the underlying function `G × G → M` of a
cocycle. -/
@[simp]
theorem Z2AddEquivCocycles₂_symm_coe (c : cocycles₂ (Rep.ofDistribMulAction ℤ G M)) :
    (((Z2AddEquivCocycles₂ G M).symm c : Z2 G M) : G × G → M) = ⇑c := (rfl)

end NumeratorDegree2

section ComparisonDegree2

variable (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G]
  (M : Type) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M]

variable [ContinuousSMul G M]

/-- **Degree 2 against Mathlib's discrete group cohomology.** The denominator is where discreteness
is used twice over: `B²` is the image of the *continuous* `1`-cochains, and over a discrete group
those exhaust `G → M`. It is `explicitH2AddEquivGroupCohomology` along the identities. -/
noncomputable def explicitH2IsoGroupCohomology :
    H2 G M ≃+ groupCohomology (Rep.ofDistribMulAction ℤ G M) 2 :=
  explicitH2AddEquivGroupCohomology (.refl G) (.refl M) fun _ _ ↦ rfl

/-- `explicitH2IsoGroupCohomology` sends the class of a continuous `2`-cocycle `z` to the class of
`z` in Mathlib's `H²`. -/
@[simp]
theorem explicitH2IsoGroupCohomology_mk (z : Z2 G M) :
    explicitH2IsoGroupCohomology G M (z : H2 G M) =
      groupCohomology.H2π _ (Z2AddEquivCocycles₂ G M z) :=
  (rfl)

-- `dsimp% only` on the left-hand side: see the comment on `explicitH1IsoGroupCohomology_symm_H1π`.

end ComparisonDegree2

end TauCeti.ContCohomology
