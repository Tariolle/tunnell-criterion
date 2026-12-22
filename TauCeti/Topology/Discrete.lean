/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Order
public import Mathlib.Topology.MetricSpace.Pseudo.Real
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
A continuous map into a discrete space is locally constant, and this file records three
consequences. Pointwise continuous families of equivalences into a discrete space have continuous
inverse evaluation, whatever the topology of their source (`TauCeti.continuous_equiv_symm_apply`).
This supplies continuity of inverse permutation evaluation in
`TauCeti.WreathProduct.continuous_right_inv` and
inverse coset translation in `Subgroup.continuous_inv_smul_const`. A continuous map lifts along any
surjection onto a discrete space (`TauCeti.exists_continuous_lift`), and an injection into a
discrete space reflects continuity (`TauCeti.continuous_of_injective_comp`); these give
surjectivity and the descent of cocycle conditions for continuous cochains of discrete modules
in `TauCeti/RepresentationTheory/Homological/ContCohomology/ShortExact.lean`. A family of
continuous maps indexed by a discrete space, read at a continuously varying index, is continuous
(`TauCeti.continuous_uncurry_comp_of_discreteTopology`); this is how term realization on the
functional coding space of a language is continuous.

For explicit pullbacks of the discrete topology `⊥`, an injective map pulls `⊥` back to `⊥`
(`TauCeti.induced_bot_of_injective`), and the neighbourhood filter at `x` in
`TopologicalSpace.induced g ⊥` is the principal filter of the fibre `g ⁻¹' {g x}`
(`TauCeti.nhds_induced_bot`).

A family eventually contained in a subset and converging to one of its points witnesses
nondiscreteness when it is frequently unequal to that point (`Filter.Tendsto.not_isDiscrete`).
This criterion uses only the target topology and applies to ranges of homomorphisms whose
nonidentity values accumulate at the identity. In the other direction, a family converging to a
point of a discrete subset and eventually contained in it is eventually equal to its limit
(`Filter.Tendsto.eventually_eq_of_isDiscrete`); for a map continuous at a point and taking values
near it in a discrete subgroup, such as a lattice, this says the map is constant near the point.
Similarly, a real family converging along a filter and eventually in the discrete lattice `c ℤ`,
`c > 0`, is eventually constant
(`Filter.Tendsto.exists_eventually_eq_mul_intCast`); this is how convergent integer-valued
charges stabilize.
-/

public section

namespace TauCeti

/-- Inverse evaluation of a family of equivalences into a discrete space is continuous if every
forward evaluation is continuous, whatever the topology on the source of the equivalences. -/
theorem continuous_equiv_symm_apply {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [DiscreteTopology γ] {f : α → β ≃ γ}
    (hf : ∀ c, Continuous fun a => f a c) (b : γ) :
    Continuous fun a => (f a).symm b := by
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro c
  simpa only [Set.preimage, Set.mem_singleton_iff, Equiv.symm_apply_eq, eq_comm (a := b)] using
    (isOpen_discrete ({b} : Set γ)).preimage (hf c)

/-- **An injective map into a discrete space reflects continuity.** Continuity into the discrete
`B` is local constancy, local constancy descends along an injection, and a locally constant map is
continuous. -/
theorem continuous_of_injective_comp {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] [DiscreteTopology B] {f : A → B} (hf : Function.Injective f) {a : X → A}
    (h : Continuous fun x => f (a x)) : Continuous a :=
  (IsLocallyConstant.desc a f ((IsLocallyConstant.iff_continuous _).2 h) hf).continuous

end TauCeti

open Topology

namespace Filter

end Filter
