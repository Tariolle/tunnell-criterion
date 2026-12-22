/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.QuotientAddGroup
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Set.Operations
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import TauCeti.Topology.Algebra.GroupAction.Discrete
import TauCeti.Topology.Discrete
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps


/-!
A short exact sequence `0 → A → B → C → 0` of **discrete** `G`-modules induces short exact
sequences of *continuous* cochains

```text
0 → Cⁿ(G, A) → Cⁿ(G, B) → Cⁿ(G, C) → 0,
```

and hence connecting homomorphisms `δ⁰ : H⁰(G, C) → H¹(G, A)` and `δ¹ : H¹(G, C) → H²(G, A)` on
the explicit low-degree complex of
`TauCeti/RepresentationTheory/Homological/ContCohomology/LowDegree.lean`. This file builds both.

Discreteness of the coefficients is used twice, once at each of the two ends of the sequence.
Discreteness of `C` gives surjectivity on cochains: a continuous cochain into `C` is locally
constant, so composing it with *any* set-theoretic section of `B → C` is still continuous
(`TauCeti.exists_continuous_lift`). Discreteness of `B` gives exactness in the middle: every
function out of `B` is continuous, so the retraction onto the image of `incl` is continuous, and a
continuous cochain into `B` that the projection kills retracts to a *continuous* cochain into `A`
(`TauCeti.ContCohomology.DiscreteShortExact.exists_continuous_incl_comp_eq`, whence
`C1_map_incl_eq_inf_ker`). Cocycle conditions descend along `incl` because an injection into a
discrete space reflects continuity; these are the general
`TauCeti.ContCohomology.mem_Z1_of_injective_comp_mem_Z1` and `mem_Z2_of_injective_comp_mem_Z2`
of `LowDegree.lean`. Discreteness of `A` and of `B` is also what makes `incl` and `proj`
continuous. For general
topological coefficients neither argument applies, since a set-theoretic section need not be
continuous and a continuous cochain need not be locally constant; the cochain sequence can still
be exact when suitable continuous lifts exist. Nothing below is asserted in that more general
setting.

The sequence is carried by a structure rather than by loose hypotheses because every statement
here is about the same sequence and has to name the same two coefficient maps.

* `TauCeti.ContCohomology.DiscreteShortExact`: a short exact sequence of discrete `G`-modules.
* `TauCeti.ContCohomology.DiscreteShortExact.toShortComplex`: the sequence as a short
  complex of canonical topological coefficient representations.
* `TauCeti.ContCohomology.DiscreteShortExact.restrict`: the same sequence over a subgroup.
* `TauCeti.ContCohomology.DiscreteShortExact.ofAddSubgroup`: the sequence `0 → N → B → B ⧸ N → 0`
  of a `G`-stable additive subgroup `N` of a discrete `G`-module `B`.
* `TauCeti.ContCohomology.DiscreteShortExact.dual`: the dual sequence
  `0 → Hom(C, N) → Hom(B, N) → Hom(A, N) → 0` of internal homs with the conjugation action,
  whenever homomorphisms `A →+ N` extend to `B`, as they do for a sequence killed by a prime `p`
  and for a sequence killed by `n` when `N` is an injective `ℤ/nℤ`-module; its maps are
  precomposition with the projection and the inclusion, which `evalPairing_dual_incl` and
  `evalPairing_dual_proj` record as compatibilities of the evaluation pairings.
* `TauCeti.ContCohomology.DiscreteShortExact.inclDistribMulActionHom` and
  `TauCeti.ContCohomology.DiscreteShortExact.projDistribMulActionHom`: the inclusion and projection
  bundled as equivariant additive homomorphisms, suitable as inputs to `explicitCoeff0`.
  `TauCeti.ContCohomology.DiscreteShortExact.ofDiscreteModuleMap_inclDistribMulActionHom` and
  `TauCeti.ContCohomology.DiscreteShortExact.ofDiscreteModuleMap_projDistribMulActionHom` identify
  their canonical coefficient maps with those of the raw homomorphisms.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitDelta0` and
  `TauCeti.ContCohomology.DiscreteShortExact.explicitDelta1`: the connecting homomorphisms
  `H⁰(G, C) → H¹(G, A)` and `H¹(G, C) → H²(G, A)`.

* `TauCeti.ContCohomology.DiscreteShortExact.C1_map_incl_eq_inf_ker` and `C1_map_proj_eq_C1`:
  exactness of `0 → C¹(X, A) → C¹(X, B) → C¹(X, C) → 0` at its middle and right nodes, with
  `C2_map_incl_eq_inf_ker` and `C2_map_proj_eq_C2` the degree-`2` instances. Exactness at the left
  node is Mathlib's `Function.Injective.comp_left` applied to `incl_injective`: postcomposition with
  `incl` is injective on all cochains `X → A`, hence on `C¹(X, A)` and on `C²(G, A)` at `X = G × G`.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitDelta0_apply` and
  `explicitDelta1_apply`: the two connecting maps evaluated on representatives, in the shape of
  Mathlib's discrete `groupCohomology.δ₀_apply` and `δ₁_apply`. They hold for an *arbitrary*
  preimage and an arbitrary representing cochain, so they are also the public form of the
  well-definedness of the two maps. The cocycle proofs in their conclusions are
  `TauCeti.ContCohomology.mem_Z1_of_injective_comp_eq_d0` and `mem_Z2_of_injective_comp_eq_d1` at
  the inclusion, which need no cocycle input of their own.

Continuity of `incl` and of `proj` is *not* carried as data: `A` and `B` are discrete, so every
map out of them is continuous. Exactness in the middle is Mathlib's `Function.Exact`, which is
`∀ b, proj b = 0 ↔ b ∈ Set.range incl`.

The cochain maps are Mathlib's `AddMonoidHom.compLeft`, postcomposition on a function space; the
statements of exactness are therefore about the image and kernel of that homomorphism restricted
to the cochain subgroup `C¹ X -`, which is `C¹(G, -)` at `X = G` and `C²(G, -)` at `X = G × G`.
The compatible-pair pullback, which moves the group as well as the coefficients, is a different
map and is not used here.

Both connecting maps are built from a *variable* preimage first, and the independence of the
choice is a theorem rather than a definitional accident; only then is the map defined by choosing
a preimage with `Function.surjInv`. The cochain-level constructions this passes through are
private, including the retraction used on the kernel of the projection, since they depend on
choices the mathematical statements must not mention; the public interface to them is
`explicitDelta0_apply` and `explicitDelta1_apply`, which hold with whatever preimage a computation
has in hand.

The cochain sequences are stated for a topological monoid `G`. The two connecting maps ask in
addition that the coefficients be discrete `G`-modules with a *continuous* action:
`[ContinuousSMul G A]` and `[ContinuousSMul G B]` for `δ⁰`, and also `[ContinuousSMul G C]` for
`δ¹`. Without it `B¹ ≤ Z¹` and `B² ≤ Z²` fail and the quotients `H1` and `H2` cannot be formed.
`δ¹` asks moreover for a continuous multiplication on `G`, which is what carries continuity
through `d¹`. Restricting the sequence to a subgroup (`DiscreteShortExact.restrict`) and the
dual sequence (`DiscreteShortExact.dual`, whose conjugation action needs inverses) ask `G` to be a
group. Profiniteness plays no part here.

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.3.2): the long
  exact cohomology sequence of a short exact sequence of discrete `G`-modules, whose degree-`≤ 2`
  connecting maps are the ones built here.
-/

public section

namespace TauCeti.ContCohomology

universe u vA vB vC vN w

/-! ### Cochain lifting

The canonical set-theoretic lift of a cochain along a surjection, from which the connecting maps
below are built. Its continuity is `TauCeti.exists_continuous_lift`'s argument. -/

section Lift

variable {X : Type w} {B : Type vB} {C : Type vC} {p : B → C}

variable [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace C] [DiscreteTopology C]

end Lift

/-- A short exact sequence `0 → A → B → C → 0` of discrete `G`-modules.

Discreteness of the three modules is what makes the continuous cochain sequences exact:
discreteness of `C` makes arbitrary set-theoretic lifts of continuous cochains continuous, and
discreteness of `B` makes the retraction onto the image of the inclusion continuous, which is
what retracts a continuous cochain killed by the projection. Continuity of the two maps is a
further consequence of it, not data. -/
@[ext]
structure DiscreteShortExact (G : Type u) [Monoid G]
    (A : Type vA) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A]
    (B : Type vB) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B]
    (C : Type vC) [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C] where
  /-- The inclusion `A → B`. -/
  incl : A →+ B
  /-- The projection `B → C`. -/
  proj : B →+ C
  /-- The inclusion is `G`-equivariant. -/
  incl_equivariant : ∀ (g : G) (a : A), incl (g • a) = g • incl a
  /-- The projection is `G`-equivariant. -/
  proj_equivariant : ∀ (g : G) (b : B), proj (g • b) = g • proj b
  /-- Exactness on the left. -/
  incl_injective : Function.Injective incl
  /-- Exactness on the right. -/
  proj_surjective : Function.Surjective proj
  /-- Exactness in the middle: `proj b = 0` exactly when `b` comes from `A`. -/
  exact : Function.Exact incl proj

namespace DiscreteShortExact

section Basic

variable {G : Type u} [Monoid G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- The composite `A → B → C` vanishes. -/
@[simp]
theorem proj_incl (a : A) : S.proj (S.incl a) = 0 := S.exact.apply_apply_eq_zero a

/-- The projection of a short exact sequence, bundled as an equivariant additive homomorphism. -/
def projDistribMulActionHom : B →+[G] C where
  toAddMonoidHom := S.proj
  map_smul' := S.proj_equivariant

@[simp]
theorem projDistribMulActionHom_apply (b : B) : S.projDistribMulActionHom b = S.proj b := (rfl)

/-- An element of `B` killed by the projection comes from `A`. -/
theorem exists_incl_eq {b : B} (hb : S.proj b = 0) : ∃ a : A, S.incl a = b := S.exact b |>.1 hb

end Basic

section CanonicalCoefficientMaps

variable {G : Type u} [Monoid G]
  {B : Type w} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]

section Incl

variable
  {A : Type w} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

end Incl

section Proj

variable
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {C : Type w} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

end Proj

end CanonicalCoefficientMaps

section OfAddSubgroup

variable {G : Type u} [Monoid G]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]

/-- The short exact sequence `0 → N → B → B ⧸ N → 0` of a `G`-stable additive subgroup `N` of a
discrete `G`-module `B`. The subgroup carries the subspace topology and the restricted action
`AddSubgroup.restrictDistribMulAction`; the quotient carries the quotient topology, which is
discrete, and the quotient action `AddSubgroup.quotientDistribMulAction`. -/
def ofAddSubgroup (N : AddSubgroup B) (hN : ∀ g : G, ∀ x ∈ N, g • x ∈ N) :
    letI := N.restrictDistribMulAction hN
    letI := N.quotientDistribMulAction hN
    DiscreteShortExact G N B (B ⧸ N) :=
  letI := N.restrictDistribMulAction hN
  letI := N.quotientDistribMulAction hN
  { incl := N.subtype
    proj := QuotientAddGroup.mk' N
    incl_equivariant := N.restrictDistribMulAction_coe_smul hN
    proj_equivariant := fun g b ↦ (N.quotientDistribMulAction_smul_mk hN g b).symm
    incl_injective := N.subtype_injective
    proj_surjective := QuotientAddGroup.mk'_surjective N
    exact := by
      rw [AddMonoidHom.exact_iff, QuotientAddGroup.ker_mk', AddSubgroup.range_subtype] }

end OfAddSubgroup

section Restrict

variable {G : Type u} [Group G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- A short exact sequence of discrete `G`-modules restricts to one of discrete `T`-modules, for
any subgroup `T ≤ G`. The two maps are unchanged; the naturality of the connecting maps under
restriction is stated against this sequence. -/
def restrict (T : Subgroup G) : DiscreteShortExact T A B C where
  incl := S.incl
  proj := S.proj
  incl_equivariant t a := S.incl_equivariant (t : G) a
  proj_equivariant t b := S.proj_equivariant (t : G) b
  incl_injective := S.incl_injective
  proj_surjective := S.proj_surjective
  exact := S.exact

@[simp]
theorem restrict_proj (T : Subgroup G) : (S.restrict T).proj = S.proj := (rfl)

end Restrict


section Retract

variable {G : Type u} [Monoid G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- The retraction of the inclusion onto its image. It is a left inverse of `S.incl` everywhere
(`retract_incl`) and a right inverse of it on the kernel of `S.proj` (`incl_retract`), which is
the only place its value is used: it is what turns a cochain into `B` killed by the projection
into a cochain into `A`. -/
private noncomputable def retract : B → A := Function.invFun S.incl

/-- On the kernel of the projection the retraction is a genuine section of the inclusion. -/
private theorem incl_retract {b : B} (hb : S.proj b = 0) : S.incl (S.retract b) = b :=
  Function.invFun_eq (S.exists_incl_eq hb)

end Retract

section Cochains

variable {G : Type u} [Monoid G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C) {X : Type w}

variable [TopologicalSpace X]

/-- A continuous cochain into `B` killed by the projection comes from a continuous cochain into
`A`, obtained by retracting the cochain pointwise. -/
theorem exists_continuous_incl_comp_eq {φ : X → B} (hφ : Continuous φ)
    (hzero : ∀ x, S.proj (φ x) = 0) : ∃ a : X → A, Continuous a ∧ ∀ x, S.incl (a x) = φ x :=
  ⟨fun x => S.retract (φ x), (continuous_of_discreteTopology (f := S.retract)).comp hφ,
    fun x => S.incl_retract (hzero x)⟩

end Cochains

section LowDegreeCochains

variable {G : Type u} [Monoid G] [TopologicalSpace G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

end LowDegreeCochains

section Delta0Cochain

variable {G : Type u} [Monoid G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- The `1`-cochain attached to an element `b : B` whose image in `C` is invariant: the retraction
of `d⁰ b`, which is killed by the projection exactly because that image is invariant. -/
private noncomputable def delta0Cochain (b : B) : G → A := fun g => S.retract (d0 G B b g)

/-- The value of the cochain representing `δ⁰` at a chosen preimage. -/
@[simp]
private theorem delta0Cochain_apply (b : B) (g : G) :
    S.delta0Cochain b g = S.retract (d0 G B b g) := (rfl)

variable {S}

/-- If the image of `b` in `C` is `G`-invariant then its coboundary `d⁰ b` is killed by the
projection, hence — the sequence being exact in the middle — comes from `A`. -/
theorem proj_d0_eq_zero {b : B} (hb : S.proj b ∈ H0 G C) (g : G) : S.proj (d0 G B b g) = 0 := by
  rw [map_d0_apply S.proj S.proj_equivariant, d0_apply,
    (FixedPoints.mem_addSubgroup G C (S.proj b)).1 hb g, sub_self]

/-- The image in `B` of the cochain representing `δ⁰` is `d⁰ b`. -/
private theorem incl_delta0Cochain {b : B} (hb : S.proj b ∈ H0 G C) (g : G) :
    S.incl (S.delta0Cochain b g) = g • b - b := by
  rw [S.delta0Cochain_apply, S.incl_retract (proj_d0_eq_zero hb g), d0_apply]

/-- The sum of two elements with invariant image again has invariant image. -/
private theorem proj_add_mem_H0 {b b' : B} (hb : S.proj b ∈ H0 G C) (hb' : S.proj b' ∈ H0 G C) :
    S.proj (b + b') ∈ H0 G C := by
  rw [map_add]
  exact add_mem hb hb'

/-- The cochain of a sum of preimages is the sum of their cochains. -/
private theorem delta0Cochain_add {b b' : B} (hb : S.proj b ∈ H0 G C)
    (hb' : S.proj b' ∈ H0 G C) :
    S.delta0Cochain (b + b') = S.delta0Cochain b + S.delta0Cochain b' := by
  refine funext fun g => S.incl_injective ?_
  rw [incl_delta0Cochain (proj_add_mem_H0 hb hb'), Pi.add_apply, map_add,
    incl_delta0Cochain hb, incl_delta0Cochain hb', smul_add]
  abel

variable (S) in
/-- The chosen preimage of an invariant of `C` has invariant image, tautologically. -/
private theorem proj_surjInv_mem_H0 (c : H0 G C) :
    S.proj (Function.surjInv S.proj_surjective (c : C)) ∈ H0 G C := by
  rw [Function.surjInv_eq S.proj_surjective]
  exact c.property

end Delta0Cochain

section Delta0

variable {G : Type u} [Monoid G] [TopologicalSpace G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B]
    [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C]
  {S : DiscreteShortExact G A B C}

/-- The cochain attached to a preimage of an invariant is a continuous `1`-cocycle. -/
private theorem delta0Cochain_mem_Z1 {b : B} (hb : S.proj b ∈ H0 G C) :
    S.delta0Cochain b ∈ Z1 G A :=
  mem_Z1_of_injective_comp_eq_d0 S.incl_injective S.incl_equivariant (incl_delta0Cochain hb)

variable [ContinuousSMul G A]

variable (S) in
/-- The class in `H¹(G, A)` of the cochain attached to a chosen preimage. The public connecting
map is this class at the preimage `Function.surjInv S.proj_surjective`; the choice does not matter
by `TauCeti.ContCohomology.DiscreteShortExact.delta0Class_congr`. -/
private noncomputable def delta0Class (b : B) (hb : S.proj b ∈ H0 G C) : H1 G A :=
  H1pi G A ⟨S.delta0Cochain b, delta0Cochain_mem_Z1 hb⟩

/-- The class attached to a preimage is represented by its `δ⁰` cochain. -/
@[simp]
private theorem delta0Class_def (b : B) (hb : S.proj b ∈ H0 G C) :
    S.delta0Class b hb = H1pi G A ⟨S.delta0Cochain b, delta0Cochain_mem_Z1 hb⟩ := (rfl)

/-- Two preimages of the same invariant of `C` give the same class: their difference comes from
`A`, and the two cochains differ by its coboundary. -/
private theorem delta0Class_congr {b b' : B} (hb : S.proj b ∈ H0 G C)
    (hb' : S.proj b' ∈ H0 G C) (h : S.proj b = S.proj b') :
    S.delta0Class b hb = S.delta0Class b' hb' := by
  obtain ⟨a₀, ha₀⟩ := S.exists_incl_eq (b := b' - b) (by rw [map_sub, h, sub_self])
  refine H1pi_eq_iff.2 (mem_B1_iff.2 ⟨-a₀, fun g => S.incl_injective ?_⟩)
  have h₁ : S.incl (S.delta0Cochain b g) = g • b - b := incl_delta0Cochain hb g
  have h₂ : S.incl (S.delta0Cochain b' g) = g • b' - b' := incl_delta0Cochain hb' g
  simp only [Pi.sub_apply]
  rw [map_sub, S.incl_equivariant, map_neg, ha₀, map_sub, h₁, h₂, smul_neg, smul_sub]
  abel

/-- The class attached to a sum of preimages is the sum of the classes. -/
private theorem delta0Class_add {b b' : B} (hb : S.proj b ∈ H0 G C)
    (hb' : S.proj b' ∈ H0 G C) :
    S.delta0Class (b + b') (proj_add_mem_H0 hb hb') =
      S.delta0Class b hb + S.delta0Class b' hb' := by
  rw [delta0Class_def, delta0Class_def, delta0Class_def, ← map_add]
  exact congrArg (H1pi G A) (Subtype.ext (delta0Cochain_add hb hb'))

variable (S)

/-- **The connecting homomorphism `δ⁰ : H⁰(G, C) → H¹(G, A)`.** Choose a preimage in `B` of an
invariant of `C` and take the class of the retraction of its coboundary. -/
noncomputable def explicitDelta0 : H0 G C →+ H1 G A :=
  AddMonoidHom.mk' (fun c => S.delta0Class _ (S.proj_surjInv_mem_H0 c)) fun c c' => by
    rw [← delta0Class_add (S.proj_surjInv_mem_H0 c) (S.proj_surjInv_mem_H0 c')]
    exact delta0Class_congr _ (proj_add_mem_H0 (S.proj_surjInv_mem_H0 c)
      (S.proj_surjInv_mem_H0 c')) (by
      rw [Function.surjInv_eq S.proj_surjective, map_add, Function.surjInv_eq S.proj_surjective,
        Function.surjInv_eq S.proj_surjective, AddSubgroup.coe_add])

/-- **`δ⁰` on representatives.** For *any* preimage `b` of an invariant `c` and any `a : G → A`
with `incl ∘ a = d⁰ b`, `a` is a continuous `1`-cocycle
(`TauCeti.ContCohomology.mem_Z1_of_injective_comp_eq_d0` at the inclusion) and its class is `δ⁰ c`.
This mirrors the shape of Mathlib's discrete `groupCohomology.δ₀_apply`. -/
theorem explicitDelta0_apply (c : H0 G C) {b : B} (hb : S.proj b = (c : C)) {a : G → A}
    (hab : ∀ g : G, S.incl (a g) = g • b - b) :
    S.explicitDelta0 c =
      H1pi G A ⟨a, mem_Z1_of_injective_comp_eq_d0 S.incl_injective S.incl_equivariant hab⟩ := by
  have hbinv : S.proj b ∈ H0 G C := by
    rw [hb]
    exact c.property
  have hcochain : a = S.delta0Cochain b :=
    funext fun g => S.incl_injective (by rw [hab, incl_delta0Cochain hbinv])
  rw [explicitDelta0, AddMonoidHom.mk'_apply,
    delta0Class_congr (S.proj_surjInv_mem_H0 c) hbinv
      (by rw [Function.surjInv_eq S.proj_surjective, hb]), delta0Class_def]
  exact congrArg (H1pi G A) (Subtype.ext hcochain.symm)

end Delta0

section Delta1Cochain

variable {G : Type u} [Monoid G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

variable {S}

end Delta1Cochain

section Delta1Lift

variable {G : Type u} [Monoid G] [TopologicalSpace G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C]
  {S : DiscreteShortExact G A B C}

end Delta1Lift

section Delta1

variable {G : Type u} [Monoid G] [TopologicalSpace G] [ContinuousMul G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B]
    [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C]
  {S : DiscreteShortExact G A B C}

variable [ContinuousSMul G A]

variable [ContinuousSMul G C]

end Delta1

end DiscreteShortExact

end TauCeti.ContCohomology

namespace TauCeti.ContCohomology.DiscreteShortExact

universe uS

open CategoryTheory

variable {G : Type*} [Monoid G]
  {A : Type uS} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type uS} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  {C : Type uS} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

-- Exposed because the generated `@[simps]` field lemmas are `rfl` proofs about this body.
/-- A short exact sequence of discrete `G`-modules as a short complex of canonical coefficient
objects in `TopRep ℤ G`. -/
@[expose, simps]
def toShortComplex : ShortComplex (TopRep.{uS} ℤ G) where
  f := ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant
  g := ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant
  zero := TopRep.hom_ext <| DFunLike.ext _ _ fun a : A ↦ S.proj_incl a

-- A pre-lemma (`simp↓`): otherwise the `@[simps]` lemma `toShortComplex_g` rewrites
-- `S.toShortComplex.g` first, and `ofDiscreteModuleMap_hom_apply` does not match the result, whose
-- implicit objects `S.toShortComplex.X₂` and `S.toShortComplex.X₃` are not reducibly
-- `ofDiscreteModule ℤ G B` and `ofDiscreteModule ℤ G C`.
/-- The projection of the coefficient short complex is the given projection on elements. -/
@[simp↓] theorem toShortComplex_g_hom_apply (b : B) :
    S.toShortComplex.g.hom b = S.proj b := rfl

/-- The middle coefficient representation has the given action. -/
@[simp] theorem toShortComplex_X₂_ρ_apply (k : G) (b : B) :
    (S.toShortComplex.X₂).ρ k b = k • b := rfl

/-- The final coefficient representation has the given action. -/
@[simp] theorem toShortComplex_X₃_ρ_apply (k : G) (c : C) :
    (S.toShortComplex.X₃).ρ k c = k • c := rfl

end TauCeti.ContCohomology.DiscreteShortExact
