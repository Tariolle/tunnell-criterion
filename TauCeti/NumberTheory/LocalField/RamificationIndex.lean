/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.ENat.Monoid
public import TauCeti.NumberTheory.LocalField.NatCastValuation
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.RingTheory.Valuation.ValuativeRel.Extension
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Polynomial.Derivative
public import Backport.Patch.Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Backport.Patch.Mathlib.RingTheory.RamificationInertia.Ramification
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic


/-!
Let `L/K` be an extension of nonarchimedean local fields whose valuations are compatible, in the
sense of `ValuativeExtension K L`. Restricting the normalized valuation `v_L` of `L` along the
algebra map gives a homomorphism `Kˣ →* Multiplicative ℤ`, and this file defines

`TauCeti.ramificationIndex K L : ℕ`

as the index of its image in the normalized value group `Multiplicative ℤ` of `L`. No
uniformizer is chosen in the definition. The characteristic property is
`TauCeti.normalizedValuation_algebraMap`: `v_L(x) = e · v_K(x)` for every `x : Kˣ`, written
multiplicatively as `normalizedValuation L x = normalizedValuation K x ^ e`. In particular the
image in `L` of **every** uniformizer of `K` has normalized valuation `e`, so later statements
never have to fix one.

The ramification index is the valuation-theoretic half of the pair `(e, f)` attached to a finite
extension of local fields; together with the residue degree it enters the fundamental identity
`e · f = [L : K]`, and it is the factor by which the algebra map scales the depth of the unit
filtration.

* `TauCeti.ramificationIndex`: the ramification index `e(L/K)` of an extension of
  nonarchimedean local fields.
* `TauCeti.IsTamelyRamified`, `TauCeti.IsWildlyRamified`: the residue characteristic does not
  divide, respectively divides, the ramification index.
* `TauCeti.IsTotallyRamified`: the ramification index equals the degree, `e(L/K) = [L : K]`.
* `TauCeti.tameRamificationIndex`: the prime-to-`p` factor `ε` in `e = ε * p ^ w`, where `p`
  is the residue characteristic and `p ∤ ε`.
* `TauCeti.wildRamificationExponent`: the `p`-adic exponent `w` in this factorization, not the
  different exponent or Serre's wild exponent. In towers, tame indices multiply and wild
  ramification exponents add.

* `TauCeti.normalizedValuation_algebraMap` and `TauCeti.toAdd_normalizedValuation_algebraMap`:
  the characteristic property `v_L(x) = e · v_K(x)` on `Kˣ`, multiplicatively and additively.
* `TauCeti.natCastValuation_eq_ramificationIndex_mul`: the same identity for the valuation of a
  natural-number cast.
* `TauCeti.normalizedValuationWithZero_algebraMap`: the same identity on all of `K`.
* `TauCeti.addVal_algebraMap`: the corresponding scaling formula on the integer rings.
* `TauCeti.dvd_ramificationIndex_of_normalizedValuation_pow_eq`: if `α` has valuation `a / q` in
  lowest terms for the valuation of `L` extending `v_K`, then `q ∣ e(L/K)`.
* `TauCeti.addVal_sum_algebraMap_mul_pow_of_irreducible`: the first `e(L/K)` powers of a
  uniformizer of `L` are orthogonal, so an `𝒪[K]`-linear combination of them has the least
  term valuation.
* `TauCeti.le_addVal_sum_algebraMap_mul_pow_iff_of_irreducible` and
  `TauCeti.ramificationIndex_mul_le_addVal_sum_algebraMap_mul_pow_iff_of_irreducible`: the
  preimage of a valuation ball of `𝒪[L]` under the coefficient map `c ↦ ∑ c i ϖ ^ i` on
  `Fin n → 𝒪[K]` is a box of powers of `𝓂[K]`, and a cube at radii divisible by `e(L/K)`.
* `TauCeti.addVal_aeval_le_addVal_aeval_derivative_add_one`: for a polynomial over `𝒪[K]`
  of degree less than `e(L/K)`, differentiation lowers its order at a uniformizer by at most one.
* `TauCeti.ramificationIndex_eq_iff`: `e` is the only natural number with that property.
* `TauCeti.ramificationIndex_pos`: the ramification index is positive.
* `TauCeti.normalizedValuation_algebraMap_irreducible` and
  `TauCeti.valuation_algebraMap_irreducible`: a uniformizer of `K` has normalized valuation `e`
  in `L`, that is, its valuation is the `e`-th power of that of a uniformizer of `L`.
* `TauCeti.map_maximalIdeal_eq_maximalIdeal_pow`: the maximal ideal of `𝒪[K]` generates
  `𝓂[L] ^ e(L/K)`.
* `TauCeti.ramificationIndex_eq_ramificationIdx`: the intrinsic ramification index agrees with
  `Ideal.ramificationIdx` of `𝓂[L]` over `𝒪[K]`.
* `TauCeti.ramificationIndex_tower`: multiplicativity `e(M/K) = e(L/K) · e(M/L)` in a tower.
* `TauCeti.isTamelyRamified_tower_iff`: a tower is tame exactly when both steps are tame.
* `TauCeti.isTamelyRamified_iff_natCast_ne_zero`: `L/K` is tamely ramified exactly when `e(L/K)`
  is nonzero in the residue field of `K`.
* `TauCeti.isTamelyRamified_iff_isUnit_natCast`: `L/K` is tamely ramified exactly when `e(L/K)`
  is a unit in `𝒪[L]`.
* `TauCeti.tameRamificationIndex_mul_pow_wildRamificationExponent`: `e = ε * p ^ w`.
* `TauCeti.tameRamificationIndex_eq_and_wildRamificationExponent_eq_iff`: uniqueness of the
  prime-to-`p` factor `ε` and the `p`-adic exponent `w`.
* `TauCeti.wildRamificationExponent_eq_zero_iff` and
  `TauCeti.tameRamificationIndex_eq_ramificationIndex_iff`: tameness is equivalent to `w = 0`
  and to `ε = e`.
* `TauCeti.wildRamificationExponent_tower` and `TauCeti.tameRamificationIndex_tower`: wild
  ramification exponents add and tame indices multiply in a tower.

The definition only uses the algebra map and the two normalized valuations, so it does not carry
the compatibility hypothesis `ValuativeExtension K L`. Apart from the unfolding lemma
`ramificationIndex_def` and the reformulations of tame and wild ramification, every public theorem
about it assumes compatibility, which makes the restricted valuation trivial on the units of
`𝒪[K]` and hence a power of `v_K`. The multiplicativity theorem `ramificationIndex_tower` is the
exception: it assumes compatibility only for the top step `M/L`, as it compares indices through
the valuations of `L` and `M` and never uses a valuation of `K`. The tame tower results
`isTamelyRamified_tower_iff`, `IsTamelyRamified.tower_bot`, `wildRamificationExponent_tower`,
and `tameRamificationIndex_tower` still require the compatible bottom step `L/K` and its residue
field. The tame index and wild ramification exponent also have unconditional defining formulas
and factorization; positivity and their characterizations assume compatibility.
Finiteness of `L/K` is used by no statement in this file.

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter I, §4.
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §6.
-/

public section
noncomputable section

open ValuativeRel IsNonarchimedeanLocalField

namespace TauCeti

section Core

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L]

variable (K L) in
/-- The ramification index `e(L/K)` of an extension of nonarchimedean local fields: the index in
`Multiplicative ℤ` of the image of `Kˣ` under the normalized valuation of `L`. For a compatible
extension this image is the subgroup of multiples of `e`, and `e` is characterized by
`normalizedValuation_algebraMap`. -/
def ramificationIndex : ℕ :=
  ((normalizedValuation L).comp (Units.map (algebraMap K L : K →* L))).range.index

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The defining formula of `ramificationIndex`: the index of the image of `Kˣ` in the normalized
value group of `L`. -/
theorem ramificationIndex_def :
    ramificationIndex K L =
      ((normalizedValuation L).comp (Units.map (algebraMap K L : K →* L))).range.index := (rfl)

/-- If the normalized valuation of `L` restricted to `Kˣ` is the `m`-th power of that of `K`,
with `m ≥ 0`, then the image has index `m`. -/
private theorem natCast_ramificationIndex_eq {m : ℤ} (hm : 0 ≤ m)
    (h : (normalizedValuation L).comp (Units.map (algebraMap K L : K →* L)) =
        (zpowGroupHom m).comp (normalizedValuation K)) :
    (ramificationIndex K L : ℤ) = m := by
  have hrange : ((normalizedValuation L).comp (Units.map (algebraMap K L : K →* L))).range =
      Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ) ^ m) := by
    rw [h, MonoidHom.range_comp, MonoidHom.range_eq_top.2 normalizedValuation_surjective]
    ext y
    simp only [Subgroup.map_top, MonoidHom.mem_range, zpowGroupHom_apply,
      Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x.toAdd, ?_⟩
      rw [← zpow_mul, mul_comm, zpow_mul]
      congr 1
      apply Multiplicative.toAdd.injective
      simp
    · rintro ⟨k, rfl⟩
      exact ⟨Multiplicative.ofAdd (1 : ℤ) ^ k, by rw [← zpow_mul, mul_comm, zpow_mul]⟩
  rw [ramificationIndex, hrange, Subgroup.index_zpowers_zpow]
  · rw [orderOf_ofAdd_eq_addOrderOf,
      addOrderOf_eq_zero (not_isOfFinAddOrder_of_isAddTorsionFree one_ne_zero)]
    simp [hm]
  · refine eq_top_iff.2 fun y _ ↦ Subgroup.mem_zpowers_iff.2 ⟨y.toAdd, ?_⟩
    apply Multiplicative.toAdd.injective
    simp

section Tame

variable (K L)

/-- An extension of nonarchimedean local fields is **tamely ramified** when the residue
characteristic does not divide its ramification index. For a general valued field tameness also
asks for a separable residue extension; that condition is automatic here, the residue fields of
nonarchimedean local fields being finite. -/
def IsTamelyRamified : Prop :=
  ¬ ringChar 𝓀[K] ∣ ramificationIndex K L

/-- The defining condition of tame ramification. -/
theorem isTamelyRamified_iff :
    IsTamelyRamified K L ↔ ¬ ringChar 𝓀[K] ∣ ramificationIndex K L := Iff.rfl

end Tame

end Core

section Total

variable (K L : Type*) [Field K]
  [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L]

end Total

section Rest

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L]

variable [ValuativeExtension K L]

/-- The normalized valuation of `L` vanishes on the image of `x : Kˣ` exactly when the normalized
valuation of `K` vanishes on `x`: the algebra map of a compatible extension carries the units of
`𝒪[K]`, and only those, to units of `𝒪[L]`. -/
theorem normalizedValuation_algebraMap_eq_one_iff (x : Kˣ) :
    normalizedValuation L (Units.map (algebraMap K L : K →* L) x) = 1 ↔
      normalizedValuation K x = 1 := by
  rw [normalizedValuation_eq_one_iff, normalizedValuation_eq_one_iff, Units.coe_map,
    MonoidHom.coe_coe, ← ValuativeExtension.mapValueGroupWithZero_valuation,
    ← map_one (ValuativeExtension.mapValueGroupWithZero K L)]
  exact ValuativeExtension.mapValueGroupWithZero_strictMono.injective.eq_iff

/-- The normalized valuation of `L` restricted to `Kˣ` is a positive power of that of `K`. The
exponent is the value in `L` of a chosen uniformizer of `K`. -/
private theorem exists_normalizedValuation_algebraMap_eq_zpow :
    ∃ m : ℤ, 0 < m ∧ (normalizedValuation L).comp (Units.map (algebraMap K L : K →* L)) =
      (zpowGroupHom m).comp (normalizedValuation K) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  set πu : Kˣ := Units.mk0 (π : K) (fun h ↦ hπ.ne_zero (Subtype.ext h))
  set φ := (normalizedValuation L).comp (Units.map (algebraMap K L : K →* L))
  refine ⟨(φ πu).toAdd, lt_of_le_of_ne ?_ ?_, ?_⟩
  · -- `π` is integral in `K`, so its image is integral in `L`.
    have hmem : ((Units.map (algebraMap K L : K →* L) πu : Lˣ) : L) ∈ 𝒪[L] := by
      rw [Valuation.mem_integer_iff, Units.coe_map, MonoidHom.coe_coe,
        ← ValuativeExtension.mapValueGroupWithZero_valuation,
        ← map_one (ValuativeExtension.mapValueGroupWithZero K L),
        ValuativeExtension.mapValueGroupWithZero_strictMono.le_iff_le]
      exact π.property
    exact (mem_integer_iff_toAdd_normalizedValuation_nonneg _).1 hmem
  · -- `π` is not a unit of `𝒪[K]`, so its image is not a unit of `𝒪[L]`.
    intro h
    have h1 : φ πu = 1 := by
      rw [← toAdd_eq_zero]
      exact h.symm
    have := (normalizedValuation_algebraMap_eq_one_iff πu).1 h1
    rw [normalizedValuation_irreducible hπ] at this
    exact absurd this (by decide)
  · -- Write `x = u * π ^ n` with `u` a unit of `𝒪[K]`; both sides are then computed at `π`.
    refine MonoidHom.ext fun x ↦ ?_
    obtain ⟨u, n, hu, rfl⟩ := exists_eq_mul_zpow_of_irreducible hπ x
    have hu' : φ u = 1 := (normalizedValuation_algebraMap_eq_one_iff u).2
      ((normalizedValuation_eq_one_iff u).2 hu)
    simp only [MonoidHom.comp_apply, zpowGroupHom_apply] at hu' ⊢
    rw [map_mul, map_mul, map_zpow, map_zpow, hu', (normalizedValuation_eq_one_iff u).2 hu,
      normalizedValuation_irreducible hπ, one_mul]
    apply Multiplicative.toAdd.injective
    simpa using mul_comm _ _

/-- The ramification index is positive. -/
theorem ramificationIndex_pos : 0 < ramificationIndex K L := by
  obtain ⟨m, hm, h⟩ := exists_normalizedValuation_algebraMap_eq_zpow (K := K) (L := L)
  have := natCast_ramificationIndex_eq hm.le h
  omega

/-- **The characteristic property of the ramification index**: the normalized valuation of `L`
restricted to `Kˣ` is the `e`-th power of the normalized valuation of `K`, that is
`v_L(x) = e · v_K(x)`. -/
@[simp]
theorem normalizedValuation_algebraMap (x : Kˣ) :
    normalizedValuation L (Units.map (algebraMap K L : K →* L) x) =
      normalizedValuation K x ^ ramificationIndex K L := by
  obtain ⟨m, hm, h⟩ := exists_normalizedValuation_algebraMap_eq_zpow (K := K) (L := L)
  have he := natCast_ramificationIndex_eq hm.le h
  rw [← zpow_natCast, he]
  exact DFunLike.congr_fun h x

/-- The characteristic property of the ramification index in additive form:
`v_L(x) = e · v_K(x)` for `x : Kˣ`. -/
theorem toAdd_normalizedValuation_algebraMap (x : Kˣ) :
    (normalizedValuation L (Units.map (algebraMap K L : K →* L) x)).toAdd =
      ramificationIndex K L * (normalizedValuation K x).toAdd := by
  rw [normalizedValuation_algebraMap, toAdd_pow, nsmul_eq_mul]

/-- The ramification index is the only natural number `n` with `v_L(x) = n · v_K(x)` for all
`x : Kˣ`. -/
theorem ramificationIndex_eq_iff {n : ℕ} :
    ramificationIndex K L = n ↔ ∀ x : Kˣ,
      normalizedValuation L (Units.map (algebraMap K L : K →* L) x) =
        normalizedValuation K x ^ n := by
  refine ⟨fun h x ↦ h ▸ normalizedValuation_algebraMap x, fun h ↦ ?_⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have := (normalizedValuation_algebraMap (L := L)
    (Units.mk0 (π : K) (fun h ↦ hπ.ne_zero (Subtype.ext h)))).symm.trans (h _)
  rw [normalizedValuation_irreducible hπ] at this
  have := congrArg Multiplicative.toAdd this
  simpa using this

/-- The image in `L` of any uniformizer of `K` has normalized valuation `e(L/K)`. -/
theorem normalizedValuation_algebraMap_irreducible {π : 𝒪[K]} (hπ : Irreducible π) :
    normalizedValuation L (Units.map (algebraMap K L : K →* L)
      (Units.mk0 (π : K) (fun h ↦ hπ.ne_zero (Subtype.ext h)))) =
        Multiplicative.ofAdd (ramificationIndex K L : ℤ) := by
  rw [normalizedValuation_algebraMap, normalizedValuation_irreducible hπ]
  apply Multiplicative.toAdd.injective
  simp

/-- The valuation in `L` of a uniformizer `π_K` of `K` is the `e(L/K)`-th power of the valuation
of a uniformizer `π_L` of `L`. -/
theorem valuation_algebraMap_irreducible {πK : 𝒪[K]} (hπK : Irreducible πK) {πL : 𝒪[L]}
    (hπL : Irreducible πL) :
    valuation L (algebraMap K L πK) = valuation L (πL : L) ^ ramificationIndex K L := by
  have hK : (πK : K) ≠ 0 := fun h ↦ hπK.ne_zero (Subtype.ext h)
  have hL : (πL : L) ≠ 0 := fun h ↦ hπL.ne_zero (Subtype.ext h)
  apply EquivLike.injective (valueGroupWithZeroIsoInt L)
  have h₁ := valueGroupWithZeroIsoInt_valuation
    (Units.map (algebraMap K L : K →* L) (Units.mk0 (πK : K) hK))
  have h₂ := valueGroupWithZeroIsoInt_valuation (Units.mk0 (πL : L) hL)
  have h₀ := normalizedValuation_algebraMap_irreducible (L := L) hπK
  simp only [Units.coe_map, MonoidHom.coe_coe, Units.val_mk0,
    normalizedValuation_irreducible hπL, toAdd_ofAdd] at h₀ h₁ h₂
  rw [h₀, toAdd_ofAdd] at h₁
  rw [h₁, map_pow, h₂, ← WithZero.exp_nsmul]
  simp

variable (K L) in
/-- The maximal ideal of `𝒪[K]` generates the `e(L/K)`-th power of the maximal ideal of `𝒪[L]`.
This is the ideal-theoretic form of the characteristic property of the ramification index. -/
theorem map_maximalIdeal_eq_maximalIdeal_pow :
    𝓂[K].map (algebraMap 𝒪[K] 𝒪[L]) = 𝓂[L] ^ ramificationIndex K L := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have hv : valuation L ((algebraMap 𝒪[K] 𝒪[L] π : 𝒪[L]) : L) =
      valuation L ((ϖ ^ ramificationIndex K L : 𝒪[L]) : L) := by
    push_cast
    rw [valuation_algebraMap_irreducible hπ hϖ, map_pow]
  have hint := Valuation.integer.integers (valuation L)
  have hass : Associated (algebraMap 𝒪[K] 𝒪[L] π) (ϖ ^ ramificationIndex K L) :=
    associated_of_dvd_dvd (hint.dvd_iff_le.2 hv.ge) (hint.dvd_iff_le.2 hv.le)
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ,
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.map_span,
    Set.image_singleton, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton]
  exact hass

variable (K L) in
/-- **The intrinsic ramification index is the ideal-theoretic one**: the index of the image of the
normalized value group is the ramification index of `𝓂[L]` over `𝒪[K]`. -/
theorem ramificationIndex_eq_ramificationIdx :
    ramificationIndex K L = 𝓂[L].ramificationIdx 𝒪[K] :=
  (IsDiscreteValuationRing.ramificationIdx_eq_of_map_maximalIdeal_eq_pow
    (map_maximalIdeal_eq_maximalIdeal_pow K L)).symm

/-- The normalized valuation of `M` on the image of `Lˣ` is that of `L` composed with the
ramification-index power map. -/
theorem normalizedValuation_comp_unitsMap_algebraMap (L M : Type*) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Field M] [ValuativeRel M]
    [TopologicalSpace M] [IsNonarchimedeanLocalField M] [Algebra L M] [ValuativeExtension L M] :
    (normalizedValuation M).comp (Units.map (algebraMap L M : L →* M)) =
      (powMonoidHom (ramificationIndex L M)).comp (normalizedValuation L) := by
  ext x
  simp

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeExtension K L] in
/-- **Multiplicativity of the ramification index in a tower** `M/L/K`:
`e(M/K) = e(L/K) · e(M/L)`. Only the compatibility of the top step `M/L` is needed. -/
theorem ramificationIndex_tower (M : Type*) [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [ValuativeExtension L M] :
    ramificationIndex K M = ramificationIndex K L * ramificationIndex L M := by
  have hcomp : (normalizedValuation M).comp (Units.map (algebraMap K M : K →* M)) =
      (powMonoidHom (ramificationIndex L M)).comp
        ((normalizedValuation L).comp (Units.map (algebraMap K L : K →* L))) := by
    rw [normalizedValuation_comp_unitsMap_tower K L M,
      normalizedValuation_comp_unitsMap_algebraMap L M, MonoidHom.comp_assoc]
  have hLM : ramificationIndex L M = (powMonoidHom (ramificationIndex L M) :
      Multiplicative ℤ →* Multiplicative ℤ).range.index := by
    refine ramificationIndex_def.trans ?_
    rw [normalizedValuation_comp_unitsMap_algebraMap L M, MonoidHom.range_comp,
      MonoidHom.range_eq_top.2 normalizedValuation_surjective, Subgroup.map_top]
  have hinj : Function.Injective (powMonoidHom (ramificationIndex L M) :
      Multiplicative ℤ →* Multiplicative ℤ) :=
    pow_left_injective ramificationIndex_pos.ne'
  rw [ramificationIndex_def, hcomp, MonoidHom.range_comp]
  refine (Subgroup.index_map_of_injective _ hinj).trans ?_
  rw [← hLM, ← ramificationIndex_def]

end Rest

section Indices

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L]

variable [ValuativeExtension K L]

variable (M : Type*) [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [Algebra L M] [Algebra K M]
  [IsScalarTower K L M] [ValuativeExtension L M]

end Indices

end TauCeti
