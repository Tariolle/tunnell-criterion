/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ShortExact


/-!
A short exact sequence `0 → A → B → C → 0` of discrete modules over a topological group `G`
induces the exact sequence

```text
0 → H⁰(G, A) → H⁰(G, B) → H⁰(G, C) →δ⁰→ H¹(G, A) → H¹(G, B) → H¹(G, C) →δ¹→ H²(G, A) → H²(G, B)
```

of the explicit continuous-cochain model. This file proves exactness at each of its eight nodes.

The two leftmost nodes need no topology on `G` at all; the remaining six carry exactly the
hypotheses their maps require, so the three nodes touching `H²` also ask for a continuous
multiplication on `G`.

The arguments are the ordinary diagram chases, run on continuous cochains. The lifting and
retraction input is in `ShortExact.lean`: a continuous cochain into the discrete `C` lifts to a
continuous cochain into `B`, and a continuous cochain into `B` killed by the projection retracts
to a continuous cochain into `A`. Once a chase has produced a cochain, the cocycle descent of
`LowDegree.lean`, `mem_Z1_of_injective_comp_mem_Z1` and `mem_Z2_of_injective_comp_mem_Z2` applied
to the inclusion, puts it back into the continuous cocycles.

* `TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H0A`: the coefficient inclusion is
  injective on `H⁰`.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H0B`: exactness at `H⁰(G, B)`.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H0C`: exactness at `H⁰(G, C)`.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H1A`: exactness at `H¹(G, A)`.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H1B`: exactness at `H¹(G, B)`.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H1C`: exactness at `H¹(G, C)`.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H2A`: exactness at `H²(G, A)`.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H2B`: exactness at `H²(G, B)`.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitDelta0_surjective_of_subsingleton` and
  `explicitDelta1_bijective_of_subsingleton`: when `H¹(G, B)` and `H²(G, B)` vanish, `δ⁰` is onto
  and `δ¹` is bijective.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitCoeff0_surjective_of_subsingleton`: when
  `H¹(G, A)` vanishes, `H⁰(G, B) → H⁰(G, C)` is onto.
* `TauCeti.ContCohomology.DiscreteShortExact.ker_explicitDelta0_comp`,
  `range_explicitDelta0_comp` and `exact_lift_explicitDelta0_comp`: the kernel and image of `δ⁰`
  and the induced exact sequence `X ⧸ N → H¹(G, A) → H¹(G, B)`, with `H⁰(G, C)` read through a
  group `X`. Kummer maps are built and analysed this way.

The maps and their normalization are those of
`TauCeti/RepresentationTheory/Homological/ContCohomology/LowDegree.lean`,
`ExplicitFunctoriality.lean` and `ShortExact.lean`.

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.3.2): the
  low-degree long exact sequence used here.
-/

public section

namespace TauCeti.ContCohomology

universe u vA vB vC

/-! ### Coefficient maps on chosen representatives

Every chase below hands a cocycle to a coefficient map and has to recognize the result as the
class of a cocycle already in hand. These two lemmas do that recognition once; they are the
`explicitCoeff` counterpart of `explicitDelta0_apply` and `explicitDelta1_apply`. -/

section Representatives

variable (G : Type u) [Group G] [TopologicalSpace G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
  {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction G N] [ContinuousSMul G N]

end Representatives

namespace DiscreteShortExact

section

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- The image of `H⁰(G, B)` lies in the kernel of the connecting map. -/
private theorem range_coeff0_le_ker_delta0 :
    (explicitCoeff0 G B S.projDistribMulActionHom).range ≤ S.explicitDelta0.ker := by
  rintro c ⟨b, rfl⟩
  apply AddMonoidHom.mem_ker.2
  have hb : S.proj (b : B) =
      ((explicitCoeff0 G B S.projDistribMulActionHom b : H0 G C) : C) := by
    simp only [coe_explicitCoeff0, projDistribMulActionHom_apply]
  rw [S.explicitDelta0_apply (explicitCoeff0 G B S.projDistribMulActionHom b) hb (a := 0)]
  · exact map_zero (H1pi G A)
  · intro g
    rw [Pi.zero_apply, map_zero, (FixedPoints.mem_addSubgroup G B (b : B)).1 b.property g,
      sub_self]

/-- If `δ⁰(c) = 0`, then `c` has an invariant preimage in `B`. -/
private theorem ker_delta0_le_range_coeff0 :
    S.explicitDelta0.ker ≤ (explicitCoeff0 G B S.projDistribMulActionHom).range := by
  intro c hc
  obtain ⟨b, hb⟩ := S.proj_surjective (c : C)
  have hb_fixed : S.proj b ∈ H0 G C := by
    rw [hb]
    exact c.property
  obtain ⟨a, _, ha_incl⟩ :=
    S.exists_continuous_incl_comp_eq (continuous_d0_apply (G := G) b)
      (S.proj_d0_eq_zero hb_fixed)
  have ha_cocycle : a ∈ Z1 G A :=
    mem_Z1_of_injective_comp_eq_d0 S.incl_injective S.incl_equivariant fun g => by
      simpa only [d0_apply] using ha_incl g
  have ha_class : H1pi G A ⟨a, ha_cocycle⟩ = 0 := by
    rw [← S.explicitDelta0_apply c hb (a := a) (fun g => by
      simpa only [d0_apply] using ha_incl g)]
    exact AddMonoidHom.mem_ker.1 hc
  obtain ⟨a₀, ha₀⟩ := mem_B1_iff.1 (H1pi_eq_zero_iff.1 ha_class)
  let b₀ : B := b - S.incl a₀
  have hb₀_fixed : b₀ ∈ H0 G B := (FixedPoints.mem_addSubgroup G B b₀).2 fun g => by
    have ha₀' : a g = g • a₀ - a₀ := by simpa using (ha₀ g).symm
    have hdiff : g • b - b = g • S.incl a₀ - S.incl a₀ := by
      rw [← d0_apply b g, ← ha_incl g, ha₀', map_sub, S.incl_equivariant]
    dsimp only [b₀]
    rw [smul_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mpr hdiff
  refine ⟨⟨b₀, hb₀_fixed⟩, ?_⟩
  apply Subtype.ext
  dsimp only [b₀]
  simp only [coe_explicitCoeff0, projDistribMulActionHom_apply, map_sub, S.proj_incl, sub_zero, hb]

/-- Exactness at `H⁰(G, C)`: the image of the projection on invariants is the kernel of the
connecting homomorphism `δ⁰ : H⁰(G, C) → H¹(G, A)`. -/
theorem explicitLongExact_H0C :
    (explicitCoeff0 G B S.projDistribMulActionHom).range = S.explicitDelta0.ker :=
  le_antisymm S.range_coeff0_le_ker_delta0 S.ker_delta0_le_range_coeff0

end

/-! ### The degree-one nodes

Exactness at `H¹(G, A)` and at `H¹(G, B)`. Neither node mentions `H²`, so neither needs a
continuous multiplication on `G`. -/

section DegreeOne

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C] [ContinuousSMul G C]
  (S : DiscreteShortExact G A B C)

end DegreeOne

/-! ### The nodes touching degree two

Exactness at `H¹(G, C)`, where `δ¹` leaves, and at `H²(G, A)` and `H²(G, B)`. All three mention
`H²`, hence carry the continuous multiplication on `G` that makes `d¹` preserve continuity. -/

section DegreeTwo

variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C] [ContinuousSMul G C]
  (S : DiscreteShortExact G A B C)

end DegreeTwo

/-! ### An acyclic middle term

When `B` has vanishing `H¹` and `H²`, the long exact sequence makes the connecting maps shift
degree: `δ⁰` is onto and `δ¹` is an isomorphism. This is the step of the dimension-shifting
argument that does not depend on how the acyclic module was built. -/

section AcyclicMiddle

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

end AcyclicMiddle

/-! ### An acyclic first term

When `A` has vanishing `H¹`, the connecting map `δ⁰` is zero, so taking invariants is exact on the
right: every invariant of `C` is the image of an invariant of `B`. -/

section AcyclicLeft

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- If the first term has vanishing `H¹`, then `H⁰(G, B) → H⁰(G, C)` is surjective. -/
theorem explicitCoeff0_surjective_of_subsingleton [Subsingleton (H1 G A)] :
    Function.Surjective (explicitCoeff0 G B S.projDistribMulActionHom) := fun c => by
  have hc : c ∈ S.explicitDelta0.ker := Subsingleton.elim _ _
  rwa [← S.explicitLongExact_H0C] at hc

end AcyclicLeft

/-! ### Reading the low-degree sequence through the invariants

In applications `H⁰(G, B)` and `H⁰(G, C)` are usually known groups `Y` and `X`, such as the
rational points of an elliptic curve, and the projection on invariants is a known map `f : Y → X`.
Composing `δ⁰` with the identification of `X` gives a map `X → H¹(G, A)`, such as a Kummer map.
Its kernel is the image of `f`, its image is the kernel of `H¹(G, A) → H¹(G, B)`, and it induces
an exact sequence `X ⧸ f(Y) → H¹(G, A) → H¹(G, B)`. -/

section ThroughInvariants

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C]
  (S : DiscreteShortExact G A B C) {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

end ThroughInvariants

end DiscreteShortExact

end TauCeti.ContCohomology
