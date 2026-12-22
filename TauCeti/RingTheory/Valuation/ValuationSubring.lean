/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.Valuation.Surjective
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
A valuation subring `A` of a field is determined by its nonunits, and a valuation subring
dominating `A` (containing it, with every nonunit of `A` a nonunit) is `A` itself. Pulling a
valuation subring back along a field homomorphism `f` detects nonunits through `f`, so a
valuation subring dominates its pullback, and conversely a valuation subring pulls back to any
valuation subring that it dominates through `f`. Units of a valuation subring stay units in any
valuation subring whose pullback contains it, and among finitely many elements of the field, not
all zero, one of largest valuation divides all the others in the valuation subring. A ring
embedded in a field is itself a field if no proper valuation subring contains its image. The
valuation ring of a surjective valuation is a proper subring once the units of its target are
nontrivial. Two elements of the valuation subring `O` of a valuation `v` have the same residue
exactly when their difference has valuation `< 1`, and, for a ring endomorphism `τ` preserving
`O` and `y ∈ O` with `y − τ y` a unit, integrality of `a + τ a`, `b + τ b` and `a + y b` forces
integrality of `b`, as used for traces along an involution of a local field.

For a group acting on `L` by ring automorphisms, the translate `g • A` of a valuation subring is
its pullback along `g⁻¹`, with units and nonunits translated accordingly; automorphisms fixing a
subfield `K` do not change the restriction to `K`.

Membership in the subring of an additive valuation is equivalent to nonnegativity.

* `AddValuation.mem_toValuation_valuationSubring_iff`: additive valuation subring membership.

* `ValuationSubring.mem_nonunits_comap`: nonunits of a pulled-back valuation subring.
* `ValuationSubring.pow_mem_iff`, `ValuationSubring.pow_mem_nonunits_iff`: membership in a
  valuation subring and in its nonunits is detected by any nonzero power.
* `ValuationSubring.valuation_map_eq_one`: units of `O` map to units of every valuation subring
  whose pullback contains `O`.
* `ValuationSubring.exists_ne_zero_and_div_mem`: among finitely many elements, not all zero, one
  is nonzero and divides all the others in `O`.
* `ValuationSubring.eq_of_le_of_nonunits_le`: a valuation subring equals any valuation subring
  dominating it.
* `ValuationSubring.isLocalHom_restrict`: a valuation subring dominates its pullback.
* `ValuationSubring.comap_eq_of_map_maximalIdeal_le`: a valuation subring `W` of `L` pulls back to
  a valuation subring `V` of `K` when `V` maps through a ring `S` into `W`, with its maximal ideal
  landing in an ideal of `S` that is sent into the nonunits of `W`.
* `RingHom.isField_of_forall_valuationSubring_eq_top`: a subring of a field lying in no proper
  valuation subring is a field.
* `RingHom.exists_valuationSubring_mem_and_image_subset_nonunits`: a ring map to a field whose
  kernel lies in a proper ideal `Q` maps into a valuation subring with `Q` sent to its nonunits.
* `RingHom.exists_valuationSubring_mem_and_mem_nonunits_iff`: for a ring map `φ` to a field and
  a prime `𝔭` containing its kernel, some valuation subring contains `φ(R)`, and `φ r` is a
  nonunit of it exactly when `r ∈ 𝔭`.
* `ValuationSubring.pointwise_smul_eq_comap`: the translate `g • A` is the pullback of `A` along
  the action of `g⁻¹`.
* `ValuationSubring.comap_algebraMap_pointwise_smul`: translates of `A` by automorphisms fixing
  `K` have the same restriction to `K`.
* `ValuationSubring.exists_comap_eq`: any valuation subring extends along a field embedding.
* `ValuationSubring.integralClosure_toSubring_le_iff`: containment of the integral closure is
  equivalent to containment of the base valuation subring upon restriction.
* `ValuationSubring.isIntegral_iff_forall_comap_le`: the integral closure is the intersection of
  valuation subrings whose restrictions contain the base valuation subring.
* `ValuationSubring.algebraMap_integralClosure_mem`: a valuation subring whose restriction
  contains the base valuation subring contains its integral closure.
* `Valuation.valuationSubring_ne_top_of_surjective`: for a surjective valuation from a field into
  a linearly ordered commutative group with zero `Γ₀` with `Γ₀ˣ` nontrivial, the valuation ring is
  a proper subring.
* `Valuation.residue_eq_residue_iff_sub_lt_one`: two elements of the valuation subring of `v` have
  the same reduction exactly when their difference has valuation `< 1`.
* `Valuation.mem_valuationSubring_of_add_mul_mem`: for a ring endomorphism `τ` preserving the
  valuation subring `O` and `y ∈ O` with `y − τ y` a unit of `O`, if `a + τ a`, `b + τ b` and
  `a + y b` lie in `O`, then so does `b`.
* `TauCeti.exists_valuationRing_of_isPrime_le`: a prime `P` and an ideal `Q ⊇ P` of an algebra
  over a local ring `V`, lying over the zero ideal and the maximal ideal of `V`, yield a map from
  the algebra to a valuation domain that is injective and local on `V`.

* [Stacks Project, Tag 00IA](https://stacks.math.columbia.edu/tag/00IA) (valuation rings
  dominating a local ring).
-/

public section

universe v

open IsLocalRing

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L]

/-- **Clearing denominators in a valuation subring.** Among finitely many elements `g i` of `K`,
`i ∈ s`, not all zero, there is a nonzero `g k` dividing all the others in `O`, namely one of
largest valuation. -/
theorem exists_ne_zero_and_div_mem (O : ValuationSubring K) {ι : Type*} {s : Finset ι}
    {g : ι → K} (h : ∃ i ∈ s, g i ≠ 0) : ∃ k ∈ s, g k ≠ 0 ∧ ∀ i ∈ s, g i / g k ∈ O := by
  obtain ⟨i₀, hi₀s, hi₀⟩ := h
  obtain ⟨k, hks, hkmax⟩ := s.exists_max_image (fun i ↦ O.valuation (g i)) ⟨i₀, hi₀s⟩
  have hgk : g k ≠ 0 := by
    intro hk
    have := hkmax i₀ hi₀s
    rw [hk, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at this
    exact hi₀ this
  refine ⟨k, hks, hgk, fun i hi ↦ ?_⟩
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ (hkmax i hi) zero_le

section Pointwise

open scoped Pointwise

variable {G : Type*} [Group G] [MulSemiringAction G L]

end Pointwise

end ValuationSubring

namespace RingHom

end RingHom

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L]

end ValuationSubring

namespace Valuation

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- The valuation ring of a surjective valuation is a proper subring once `Γ₀ˣ` is nontrivial. -/
theorem valuationSubring_ne_top_of_surjective [Nontrivial Γ₀ˣ] (v : Valuation K Γ₀)
    (hv : Function.Surjective v) : v.valuationSubring ≠ ⊤ :=
  fun h ↦ (valuationSubring_eq_top_iff v).mp h (isNontrivial_of_surjective hv)

end Valuation

namespace TauCeti

end TauCeti

namespace AddValuation

end AddValuation

namespace ValuationSubring

end ValuationSubring
