/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Proof-only: right translation of an inner regular Haar measure scales by the modular character.
-- Proof-only: change of variables in set integrals along a measurable embedding.
-- Proof-only: pushing a measure forward along a measurable embedding.
-- Proof-only: an open subgroup has finite index in a compact subgroup.

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Measure.AEMeasurable
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
This file records measure formulas for finite families of disjoint additive translates.  In
lattice-point counting, the formula turns disjoint translates of a fundamental-domain cell into
measure bounds that can be compared with the number of cells. Dually, a set that each point sees
in only boundedly many of infinitely many translates inside a subgroup of finite measure is null
in that subgroup; over a local field this shows without Fubini's theorem that a set meeting every
line of a fixed direction in boundedly many points is null. It also records that inverting or
negating a probability measure gives a probability measure, so that the law of `X⁻¹` or `-X` can
be used wherever a probability law is expected, that pulling a left- or right-invariant measure
back along a group homomorphism, in particular to a subgroup, keeps it left- or right-invariant
without any measurability hypotheses (for subgroups as typeclass instances), that pushing a
right-invariant measure forward along a surjective measurable homomorphism keeps it
right-invariant, that the product
`volume` of left- or right-invariant measure spaces (such as Lebesgue measure on `ℝ × ℝ`) is
left- or right-invariant, and that restricting
an inversion-invariant measure to a symmetric set, or weighting it by an even density, keeps it
inversion-invariant. Likewise, restricting a left-invariant measure to a set that is invariant
up to null sets under every left translation keeps it left-invariant, and for a measure that is
also inversion-invariant the map `x ↦ g / x` (the point reflection `x ↦ g - x` in additive
notation) preserves its restriction to a set that the map sends onto itself. A left-invariant
probability measure gives mass `n⁻¹` to a measurable subgroup of finite index `n`, since its
`n` cosets have equal mass and partition the group, and a surjective homomorphism onto a finite
group with measurable kernel splits a left-invariant measure evenly among its fibres, the
translates of the kernel. Finally, for an
inner regular measure whose right translations are quasi-measure-preserving—in particular any
inner regular Haar measure on a locally compact group—if an open set `U` lies up to a null set
inside a null-measurable set `V` satisfying `V * s ⊆ V`, then `U * s` (such as the subgroup
saturation `(QuotientGroup.mk : G → G ⧸ N) ⁻¹' (QuotientGroup.mk '' U) = U * N`) also lies in `V`
up to a null set. In a first-countable topological group with measurable open sets and measurable
multiplication, a compact set of positive measure for a left-invariant measure finite on compact
sets forces the group to be locally compact
(`IsCompact.locallyCompactSpace_of_measure_ne_zero_of_group`), and in a weakly locally compact group
a left-invariant measure of finite mass that is positive on open sets forces the group to be
compact.

* `Measure.measure_biUnion_sub_mem`: a finite disjoint union of translates has measure
  equal to the number of translates times the measure of the original set.
* `Measure.measure_inter_addSubgroup_eq_zero_of_encard_le`: if `x + w j ∈ Z` holds for at most
  `D` indices `j`, for every `x`, where the translations `w j` range over infinitely many indices
  in a subgroup `H` of finite measure, then `Z ∩ H` is null.
* `Measure.isProbabilityMeasure_inv`, `Measure.isProbabilityMeasure_neg`: the inverse and the
  negation of a probability measure are probability measures.
* `Measure.map_inv_comp`, `Measure.map_neg_comp`: composing a pushforward from the inverted or
  negated measure with inversion or negation recovers the original pushforward.
* `Measure.ae_inv_mem_preimage`, `Measure.ae_neg_mem_preimage`: a full-mass set reflects to a
  full-mass set for the inverted or negated measure.
* `Measure.isInvInvariant_restrict`, `Measure.isNegInvariant_restrict`,
  `Measure.isInvInvariant_withDensity`, `Measure.isNegInvariant_withDensity`: restriction to a
  symmetric set and an even density preserve inversion or negation invariance.
* `Measure.isMulLeftInvariant_restrict`, `Measure.isAddLeftInvariant_restrict`: restriction to a
  set invariant up to null sets under left translations preserves left invariance.
* `Measure.measurePreserving_div_left_restrict`, `Measure.measurePreserving_sub_left_restrict`:
  for a left- and inversion-invariant measure, `x ↦ g / x` (or the point reflection `x ↦ g - x`)
  preserves the restriction of the measure to a set that it maps onto itself.
* `Measure.isMulLeftInvariant_comap`, `Measure.isAddLeftInvariant_comap`,
  `Measure.isMulRightInvariant_comap`, `Measure.isAddRightInvariant_comap`: the pullback of a
  left- or right-invariant measure along a group homomorphism is left- or right-invariant, without
  measurability hypotheses on the homomorphism.
* `Measure.isMulLeftInvariant_comap_subtype`, `Measure.isAddLeftInvariant_comap_subtype`,
  `Measure.isMulRightInvariant_comap_subtype`, `Measure.isAddRightInvariant_comap_subtype`: the
  instances for the pullback of an invariant measure to a subgroup, without measurability
  hypotheses on the subgroup.
* `Measure.isMulRightInvariant_map`, `Measure.isAddRightInvariant_map`: the push-forward of a
  right-invariant measure along a surjective measurable homomorphism is right-invariant.
* `Subgroup.measure_eq_inv_index`, `AddSubgroup.measure_eq_inv_index`: a left-invariant
  probability measure gives mass `n⁻¹` to a measurable subgroup of finite index `n`.
* `Subgroup.relIndex_mul_measure_inf`, `Subgroup.measure_inf_eq_inv_relIndex`: for `K` compact and
  `H` open in a topological group, `[K : H ∩ K] · μ(H ∩ K) = μ(K)` for a left-invariant `μ`, so
  `μ(H ∩ K) = [K : H ∩ K]⁻¹` when `μ(K) = 1`.
* `Measure.isMulLeftInvariant_volume_prod`, `Measure.isAddLeftInvariant_volume_prod`,
  `Measure.isMulRightInvariant_volume_prod`, `Measure.isAddRightInvariant_volume_prod`: the
  instances for the `volume` of a product of invariant measure spaces.
* `IsOpen.measure_mul_sdiff_eq_zero_of_quasiMeasurePreserving`,
  `IsOpen.measure_add_sdiff_eq_zero_of_quasiMeasurePreserving`,
  `IsOpen.measure_mul_sdiff_eq_zero`, `IsOpen.measure_add_sdiff_eq_zero`: if an open set `U` has
  `μ (U \ V) = 0` for a `μ`-null-measurable set `V` invariant under right multiplication (or
  addition) by `s`, then `μ ((U * s) \ V) = 0` (or `μ ((U + s) \ V) = 0`) for any inner regular
  measure with quasi-measure-preserving right translations, and in particular for any inner
  regular Haar measure on a locally compact group.
* `measure_preimage_monoidHom`, `measure_preimage_addMonoidHom`: for a surjective homomorphism
  `φ : G → F` onto a finite group with measurable kernel and a left-invariant measure `μ` on `G`,
  the preimage of `T ⊆ F` has measure `#T / #F · μ G`.
* `IsCompact.locallyCompactSpace_of_measure_ne_zero_of_group`,
  `IsCompact.locallyCompactSpace_of_measure_ne_zero_of_addGroup`: in a first-countable
  topological group with measurable open sets and measurable multiplication (or addition), a
  compact set of positive measure for a left-invariant measure finite on compact sets forces the
  group to be locally compact.
* `Measure.compactSpace_of_isMulLeftInvariant_of_isFiniteMeasure`,
  `Measure.compactSpace_of_isAddLeftInvariant_of_isFiniteMeasure`: a weakly locally compact
  group with a left-invariant measure of finite mass, positive on open sets, is compact.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace TauCeti

variable {E : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]

end TauCeti

namespace MeasureTheory.Measure

section InvolutiveInv

variable {G : Type*} [MeasurableSpace G] [InvolutiveInv G] [MeasurableInv G] {μ : Measure G}

end InvolutiveInv

section LeftInvariant

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]

end LeftInvariant

end MeasureTheory.Measure

/-! ### Open subgroups of a compact subgroup

The two results of this section are adapted from grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic PBC), `src/Lib/Adelic/Hecke/Basic.lean`
(`New.relIndex_mul_measure_inf`, `New.measure_inter_eq_inv_relIndex`). -/

section RelIndex

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] {H K : Subgroup G}

end RelIndex

namespace MeasureTheory

end MeasureTheory

section MulSdiff

end MulSdiff

section LocallyCompact

open Filter Function

open scoped Topology

end LocallyCompact

section CompactSpace

end CompactSpace
