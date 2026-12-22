/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.Unramified.LocalRing
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.RingHom.Unramified
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import TauCeti.RingTheory.Etale.FlatUnramified
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Let `L/K` be an extension of nonarchimedean local fields whose valuations are compatible, in the
sense of `ValuativeExtension K L`. This file defines the predicate

`TauCeti.IsUnramified K L`

by the condition that the value group of `K` is carried onto that of `L`, in the form
`ramificationIndex K L = 1`. For a general valued field the arithmetic notion also asks the
residue extension `𝓀[L] / 𝓀[K]` to be separable; that condition is automatic here, because the
residue field of a nonarchimedean local field is finite and hence perfect, so it is not part of
the predicate and is available as an instance whenever the comparison with the étale notions
needs it.

The file proves the equivalent forms of the predicate that later work uses: the value-group form,
the valuation form `v_L ∘ algebraMap = v_K`, the ideal form `𝓂[K] 𝒪[L] = 𝓂[L]`, the degree form
`f(L/K) = [L : K]`, and the comparison with `Algebra.FormallyUnramified 𝒪[K] 𝒪[L]`,
`Algebra.IsUnramifiedAt 𝒪[K] 𝓂[L]` and `Algebra.Etale 𝒪[K] 𝒪[L]`, which makes Mathlib's
unramifiedness and étale theory available for extensions of local fields. Unramifiedness is also
shown to be stable in a tower in both directions.

The ideal form is what makes the integers of an unramified extension a lattice modelled on the
residue extension: reduction modulo `𝓂[K] 𝒪[L] = 𝓂[L]` loses no generators, by
`TauCeti.IsLocalRing.span_residue_image_eq_top_iff_span_eq_top`, and the two extensions have the
same degree. Bases therefore correspond in both directions: a family of elements of `𝒪[L]`
lifting a basis of `𝓀[L]` over `𝓀[K]` is a basis of `𝒪[L]` over `𝒪[K]`, and the reduction of a
basis of `𝒪[L]` over `𝒪[K]` is a basis of `𝓀[L]` over `𝓀[K]`. These integral bases are the
computational input to the norm and trace of an unramified extension.

* `TauCeti.IsUnramified`: an extension of nonarchimedean local fields is unramified when its
  ramification index is `1`.
* `TauCeti.IsUnramified.basisOfResidueBasis`: the integral basis of `𝒪[L]` over `𝒪[K]` given by
  a family lifting a basis of `𝓀[L]` over `𝓀[K]`.
* `TauCeti.IsUnramified.residueBasis`: the basis of `𝓀[L]` over `𝓀[K]` given by the reduction of
  a basis of `𝒪[L]` over `𝒪[K]`.

* `TauCeti.isUnramified_iff_ramificationIndex_eq_one`: the predicate is `e(L/K) = 1`.
* `TauCeti.isUnramified_iff_normalizedValuation_comp_unitsMap_surjective`: `L/K` is unramified
  exactly when the normalized value group of `K` is carried onto that of `L`.
* `TauCeti.isUnramified_iff_normalizedValuation_algebraMap`: `L/K` is unramified exactly when the
  normalized valuation of `L` restricts to that of `K`.
* `TauCeti.isUnramified_iff_map_maximalIdeal_eq`: `L/K` is unramified exactly when `𝓂[K]`
  generates `𝓂[L]`.
* `TauCeti.IsUnramified.exists_associated_algebraMap`: in an unramified extension every integer
  of `L` is associated to the image of an integer of `K`.
* `TauCeti.IsUnramified.irreducible_algebraMap`: in an unramified extension a uniformizer of `K`
  stays a uniformizer of `L`.
* `TauCeti.isUnramified_iff_inertiaDegree_eq_finrank`: `L/K` is unramified exactly when
  `f(L/K) = [L : K]`.
* `TauCeti.isUnramified_of_finrank_eq_one`: a degree-one extension is unramified.
* `TauCeti.IsUnramified.isTamelyRamified`: an unramified extension is tamely ramified.
* `TauCeti.IsUnramified.wildRamificationExponent_eq_zero` and
  `TauCeti.IsUnramified.tameRamificationIndex_eq_one`: an unramified extension has wild
  ramification exponent zero and tame index one.
* `TauCeti.isUnramified_tower_iff`, `TauCeti.IsUnramified.trans`,
  `TauCeti.IsUnramified.tower_bot` and `TauCeti.IsUnramified.tower_top`: `M/K` is unramified
  exactly when both steps of a tower `M/L/K` are.
* `TauCeti.IsUnramified.ramificationIndex_tower_eq`,
  `TauCeti.IsUnramified.inertiaDegree_tower_eq` and
  `TauCeti.IsUnramified.isTotallyRamified_iff_finrank_eq`: over an unramified `L/K`, the top
  step `M/L` has the ramification index of `M/K`, has residue degree `f(M/K) / [L : K]`, and is
  totally ramified exactly when `[L : K] = f(M/K)`.
* `TauCeti.IsUnramified.wildRamificationExponent_tower_eq` and
  `TauCeti.IsUnramified.tameRamificationIndex_tower_eq`: over an unramified `L/K`, the top
  step `M/L` has the wild ramification exponent and tame index of `M/K`.
* `TauCeti.isUnramified_iff_formallyUnramified`, `TauCeti.isUnramified_iff_isUnramifiedAt` and
  `TauCeti.isUnramified_iff_etale`: the comparison with Mathlib's `Algebra.FormallyUnramified`,
  `Algebra.IsUnramifiedAt` and `Algebra.Etale` for `𝒪[L]` over `𝒪[K]`.
* `TauCeti.IsUnramified.finrank_integerRing_eq_finrank_residueField`: the rank of `𝒪[L]` over
  `𝒪[K]` is the degree of the residue extension.
* `TauCeti.IsUnramified.residueBasis_repr`: the coordinates of a residue in the residue basis
  are the residues of the integral coordinates.
* `TauCeti.IsUnramified.isUnit_iff_exists_isUnit_repr`: an integer of `L` is a unit exactly when
  one of its coordinates in an integral basis is a unit.
* `TauCeti.IsUnramified.residueBasis_basisOfResidueBasis` and
  `TauCeti.IsUnramified.basisOfResidueBasis_residueBasis`: the two constructions are mutually
  inverse.
* `TauCeti.IsUnramified.exists_basis_residue_eq`: every basis of the residue extension is the
  reduction of an integral basis.

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter I, §4 and Chapter III, §5.
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §7.
-/

public section

open ValuativeRel IsLocalRing

namespace TauCeti

section

variable {K L : Type*} [Field K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L]

variable (K L) in
/-- An extension `L/K` of nonarchimedean local fields with compatible valuations is
**unramified** when the normalized value group of `K` is carried onto that of `L`, that is
`e(L/K) = 1`.

For a general valued field the notion also asks the residue extension `𝓀[L] / 𝓀[K]` to be
separable, the other half of Mathlib's criterion
`Algebra.FormallyUnramified.iff_map_maximalIdeal_eq`. That condition is automatic for
nonarchimedean local fields, whose residue fields are finite and hence perfect, so it is not a
field of the class: `Algebra.IsSeparable 𝓀[K] 𝓀[L]` is an instance.

Like `ramificationIndex` and `IsTotallyRamified`, the predicate takes only the valuation of `L`
as a parameter; the compatibility `ValuativeExtension K L` is a hypothesis of the theorems that
use it. -/
class IsUnramified : Prop where
  /-- The ramification index of an unramified extension is `1`. -/
  ramificationIndex_eq_one : ramificationIndex K L = 1

attribute [simp] IsUnramified.ramificationIndex_eq_one

variable (K L) in
/-- **An extension of nonarchimedean local fields is unramified exactly when `e(L/K) = 1`.** -/
theorem isUnramified_iff_ramificationIndex_eq_one :
    IsUnramified K L ↔ ramificationIndex K L = 1 :=
  ⟨fun _ ↦ IsUnramified.ramificationIndex_eq_one, fun h ↦ ⟨h⟩⟩

end

section

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

variable (K L) in
/-- **An extension of nonarchimedean local fields is unramified exactly when the maximal ideal of
`𝒪[K]` generates the maximal ideal of `𝒪[L]`.** -/
theorem isUnramified_iff_map_maximalIdeal_eq :
    IsUnramified K L ↔ 𝓂[K].map (algebraMap 𝒪[K] 𝒪[L]) = 𝓂[L] := by
  rw [isUnramified_iff_ramificationIndex_eq_one, map_maximalIdeal_eq_maximalIdeal_pow]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  refine ⟨fun h ↦ by rw [h, pow_one], fun h ↦ ?_⟩
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton] at h
  have hdvd : ϖ ^ ramificationIndex K L ∣ ϖ ^ 1 := by simpa using h.dvd
  have := (pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).1 hdvd
  have := ramificationIndex_pos (K := K) (L := L)
  omega

/-- In an unramified extension the maximal ideal of `𝒪[K]` generates the maximal ideal of
`𝒪[L]`. -/
@[simp]
theorem IsUnramified.map_maximalIdeal [IsUnramified K L] :
    𝓂[K].map (algebraMap 𝒪[K] 𝒪[L]) = 𝓂[L] :=
  (isUnramified_iff_map_maximalIdeal_eq K L).1 ‹_›

end

section

variable {K L : Type*} [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

end

section

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L]

section

variable [ValuativeExtension K L]

variable (K L) in
/-- **An extension of nonarchimedean local fields is unramified exactly when its residue degree
is its degree**, that is `f(L/K) = [L : K]`. -/
theorem isUnramified_iff_inertiaDegree_eq_finrank :
    IsUnramified K L ↔ inertiaDegree K L = Module.finrank K L := by
  rw [isUnramified_iff_ramificationIndex_eq_one, ← ramificationIndex_mul_inertiaDegree]
  refine ⟨fun h ↦ by rw [h, one_mul], fun h ↦ ?_⟩
  exact Nat.eq_of_mul_eq_mul_right inertiaDegree_pos (by rw [← h, one_mul])

/-- A degree-one extension of nonarchimedean local fields is unramified. -/
theorem isUnramified_of_finrank_eq_one (h : Module.finrank K L = 1) : IsUnramified K L :=
  ⟨(mul_eq_one.mp ((ramificationIndex_mul_inertiaDegree K L).trans h)).1⟩

/-- In an unramified extension the residue degree is the degree of the extension. -/
@[simp]
theorem IsUnramified.inertiaDegree_eq_finrank [IsUnramified K L] :
    inertiaDegree K L = Module.finrank K L :=
  (isUnramified_iff_inertiaDegree_eq_finrank K L).1 ‹_›

end

section

variable (K L)

/-- An unramified extension of nonarchimedean local fields is tamely ramified: its ramification
index `1` is prime to the residue characteristic. -/
theorem IsUnramified.isTamelyRamified [IsUnramified K L] : IsTamelyRamified K L := by
  rw [isTamelyRamified_iff, IsUnramified.ramificationIndex_eq_one, Nat.dvd_one]
  exact (CharP.prime_ringChar 𝓀[K]).ne_one

end

end

section Tower

section

variable (K L : Type*) [Field K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] (M : Type*) [Field M] [ValuativeRel M]
  [TopologicalSpace M] [IsNonarchimedeanLocalField M] [Algebra L M] [Algebra K M]
  [IsScalarTower K L M] [ValuativeExtension L M]

/-- **Unramifiedness in a tower** `M/L/K`: the extension `M/K` is unramified exactly when both
`L/K` and `M/L` are. -/
theorem isUnramified_tower_iff :
    IsUnramified K M ↔ IsUnramified K L ∧ IsUnramified L M := by
  simp only [isUnramified_iff_ramificationIndex_eq_one,
    ramificationIndex_tower (K := K) (L := L) M, mul_eq_one]

/-- The bottom step of an unramified tower is unramified. -/
theorem IsUnramified.tower_bot [IsUnramified K M] : IsUnramified K L :=
  ((isUnramified_tower_iff K L M).1 ‹_›).1

end

section

variable (K L : Type*) [Field K] [Field L] [Algebra K L] (M : Type*) [Field M]
  [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M] [Algebra L M]
  [Algebra K M] [IsScalarTower K L M]

end

section

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] (M : Type*) [Field M] [ValuativeRel M]
  [TopologicalSpace M] [IsNonarchimedeanLocalField M] [Algebra L M] [Algebra K M]
  [IsScalarTower K L M] [ValuativeExtension L M] [ValuativeExtension K M]

end

section

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] (M : Type*)
  [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra L M] [Algebra K M] [IsScalarTower K L M] [ValuativeExtension L M]

variable [ValuativeExtension K M]

end

end Tower

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

variable (K L) in
/-- **An extension of nonarchimedean local fields is unramified exactly when `𝒪[L]` is formally
unramified over `𝒪[K]`.** -/
theorem isUnramified_iff_formallyUnramified :
    IsUnramified K L ↔ Algebra.FormallyUnramified 𝒪[K] 𝒪[L] := by
  rw [Algebra.FormallyUnramified.iff_map_maximalIdeal_eq, isUnramified_iff_map_maximalIdeal_eq]
  exact ⟨fun h ↦ ⟨inferInstance, h⟩, fun h ↦ h.2⟩

variable (K L) in
/-- **An extension of nonarchimedean local fields is unramified exactly when `𝒪[L]` is étale over
`𝒪[K]`.** -/
theorem isUnramified_iff_etale : IsUnramified K L ↔ Algebra.Etale 𝒪[K] 𝒪[L] := by
  rw [isUnramified_iff_formallyUnramified]
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  -- `𝒪[L]` is finite and free over the noetherian ring `𝒪[K]`, so it is flat and of finite
  -- type, and étale is then the same as formally unramified.
  exact Algebra.Etale.of_formallyUnramified_of_flat_of_isNoetherianRing

/-! ### The integral basis attached to a residue basis -/

section ResidueBasis

variable {ι : Type*} [Fintype ι]

end ResidueBasis

end TauCeti
