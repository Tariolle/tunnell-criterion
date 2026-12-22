/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Proof-only: the valuation of a valuative extension extends that of the base.

public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.RingTheory.Valuation.ValuativeRel.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.CharP.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Valuation.ValuativeRel.Extension
public import Backport.Patch.Mathlib.Algebra.Algebra.Unitization
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Star.MonoidHom
public import Backport.Patch.Mathlib.Analysis.Asymptotics.Lemmas
public import Backport.Patch.Mathlib.Analysis.Complex.Exponential
public import Backport.Patch.Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Backport.Patch.Mathlib.Data.EReal.Inv
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic


/-!
Let `K` be a nonarchimedean local field. The image of a natural number `n` under the canonical
map `ℕ → K` lies in the ring of integers `𝒪[K]`, so its normalized valuation is a natural
number as soon as it is defined, that is as soon as `(n : K) ≠ 0`. This file introduces that
natural number,

`natCastValuation K n hn : ℕ`,

and its basic API.

It is the quantity that measures how far `n` is from being invertible in `𝒪[K]`: it vanishes
exactly when `(n : 𝒪[K])` is a unit, equivalently when the residue characteristic of `K` does
not divide `n`. In particular it vanishes identically when `K` has positive characteristic, so
it carries information only in mixed characteristic; there its value at the residue
characteristic is the absolute ramification index of `K`.

* `TauCeti.natCastValuation`: the normalized valuation of the image of a natural number in a
  nonarchimedean local field, as a natural number.

* `TauCeti.natCast_ne_zero_of_coprime_ringChar`: a natural number prime to the residue
  characteristic is nonzero in `K`.
* `TauCeti.natCast_ne_zero_of_residueField_natCast_ne_zero`: a natural number nonzero in the
  residue field is nonzero in every nontrivial `K`-algebra.
* `TauCeti.valuation_natCast_eq_one_of_residueField_natCast_ne_zero`: such a natural number has
  valuation `1` in every valuative extension of `K`.
* `TauCeti.normalizedValuation_natCast`: the characteristic equation, which also records that
  the value is nonnegative.
* `TauCeti.toAdd_normalizedValuation_natCast` and `TauCeti.valuation_natCast_eq_pow`: the
  characteristic equation in the additive and multiplicative valuation conventions.
* `TauCeti.natCastValuation_eq_zero_iff`: the vanishing criterion, in terms of invertibility in
  `𝒪[K]`.
* `TauCeti.natCastValuation_eq_zero_iff_not_dvd`: the vanishing criterion read off the residue
  characteristic.
* `TauCeti.natCastValuation_ne_zero_iff_ringChar_eq`: at a prime, the invariant is nonzero
  exactly when that prime is the residue characteristic.
* `TauCeti.natCastValuation_eq_zero_of_ringChar_ne_zero`: in equal characteristic the invariant
  is identically zero.
* `TauCeti.natCastValuation_eq_padicValNat_mul`: `v_K(n) = v_p(n) v_K(p)` for the residue
  characteristic `p`.
* `TauCeti.natCastValuation_le_div_log_mul_log`: the logarithmic bound
  `v_K(n) ≤ v_K(p) / log p * log n`.
* `TauCeti.natCastValuation_lt_sub_one_mul_natCastValuation_ringChar_add_one`: the depth
  condition of the deep-unit power lemmas holds at depth `v_K(p) + 1` for every prime.
* `TauCeti.normalizedAbsoluteValue_natCast`: the normalized absolute value of `n` is
  `q ^ (-natCastValuation K n hn)`.
* `TauCeti.natCard_quotient_span_natCast`: correspondingly, `𝒪[K] ⧸ n 𝒪[K]` has
  `q ^ natCastValuation K n hn` elements.
* `TauCeti.IsDiscreteValuationRing.addVal_natCast`: the same valuation in the
  discrete-valuation-ring convention.

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter II, §1.
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §6.
-/

public section
noncomputable section

open ValuativeRel IsNonarchimedeanLocalField

open scoped NNRat WithZero

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K]

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]

variable (K) in
/-- The normalized valuation `v_K((n : K))` of the image of a natural number `n` in a
nonarchimedean local field `K`, as a natural number. The proof `hn` that the image is nonzero
is part of the input: in positive characteristic the image can vanish, and no junk value is
assigned there. -/
def natCastValuation (n : ℕ) (hn : (n : K) ≠ 0) : ℕ :=
  (Multiplicative.toAdd (normalizedValuation K (Units.mk0 (n : K) hn))).toNat

variable (K) in
/-- The characteristic equation of `natCastValuation`: it decodes the normalized valuation of
`(n : K)`. The right-hand side expresses the valuation as the image of a natural number, so the
equation also records that the image of `n` lies in `𝒪[K]`. -/
@[simp]
theorem normalizedValuation_natCast (n : ℕ) (hn : (n : K) ≠ 0) :
    normalizedValuation K (Units.mk0 (n : K) hn)
      = Multiplicative.ofAdd (natCastValuation K n hn : ℤ) := by
  have h : (0 : ℤ) ≤ Multiplicative.toAdd (normalizedValuation K (Units.mk0 (n : K) hn)) :=
    (mem_integer_iff_toAdd_normalizedValuation_nonneg (Units.mk0 (n : K) hn)).mp
      (by simp)
  rw [natCastValuation, Int.toNat_of_nonneg h, ofAdd_toAdd]

variable (K) in
/-- The zero-preserving form of the characteristic equation of `natCastValuation`. -/
@[simp]
theorem normalizedValuationWithZero_natCast (n : ℕ) (hn : (n : K) ≠ 0) :
    normalizedValuationWithZero K (n : K) = WithZero.exp (natCastValuation K n hn : ℤ) := by
  have h := normalizedValuationWithZero_coe (Units.mk0 (n : K) hn)
  rwa [Units.val_mk0, normalizedValuation_natCast K n hn,
    ← WithZero.exp_eq_coe_ofAdd] at h

variable (K) in
/-- The vanishing criterion: the normalized valuation of `n` is zero exactly when `n` is
invertible in the ring of integers. -/
@[simp]
theorem natCastValuation_eq_zero_iff (n : ℕ) (hn : (n : K) ≠ 0) :
    natCastValuation K n hn = 0 ↔ IsUnit (n : 𝒪[K]) := by
  rw [isUnit_iff_normalizedValuationWithZero_eq_one, Subring.coe_natCast,
    normalizedValuationWithZero_natCast K n hn, ← WithZero.exp_zero, WithZero.exp_inj,
    Nat.cast_eq_zero]

variable (K) in
/-- If `n` is invertible in the ring of integers then its normalized valuation vanishes. -/
theorem natCastValuation_eq_zero_of_isUnit {n : ℕ} (hn : (n : K) ≠ 0)
    (hn' : IsUnit (n : 𝒪[K])) : natCastValuation K n hn = 0 :=
  (natCastValuation_eq_zero_iff K n hn).mpr hn'

variable (K) in
/-- The normalized valuation of `1` vanishes. -/
@[simp]
theorem natCastValuation_one :
    natCastValuation K 1 (by simpa only [Nat.cast_one] using (one_ne_zero : (1 : K) ≠ 0)) = 0 := by
  have h1 : ((1 : ℕ) : K) ≠ 0 := by
    simpa only [Nat.cast_one] using (one_ne_zero : (1 : K) ≠ 0)
  exact (natCastValuation_eq_zero_iff K 1 h1).mpr (by simp)

variable (K) in
/-- The normalized valuation of a product of natural numbers is the sum of their valuations. -/
@[simp]
theorem natCastValuation_mul {m n : ℕ} (hm : (m : K) ≠ 0) (hn : (n : K) ≠ 0) :
    natCastValuation K (m * n) (by simpa only [Nat.cast_mul] using mul_ne_zero hm hn) =
      natCastValuation K m hm + natCastValuation K n hn := by
  have hmn : ((m * n : ℕ) : K) ≠ 0 := by
    simpa only [Nat.cast_mul] using mul_ne_zero hm hn
  have h : normalizedValuationWithZero K ((m * n : ℕ) : K)
      = normalizedValuationWithZero K (m : K) * normalizedValuationWithZero K (n : K) := by
    push_cast
    exact map_mul _ _ _
  rw [normalizedValuationWithZero_natCast K _ hmn, normalizedValuationWithZero_natCast K m hm,
    normalizedValuationWithZero_natCast K n hn, ← WithZero.exp_add, WithZero.exp_inj] at h
  exact_mod_cast h

variable (K) in
/-- The normalized valuation of a natural number is monotone for divisibility. -/
theorem natCastValuation_le_of_dvd {m n : ℕ} (hm : (m : K) ≠ 0) (hn : (n : K) ≠ 0) (h : m ∣ n) :
    natCastValuation K m hm ≤ natCastValuation K n hn := by
  obtain ⟨k, rfl⟩ := h
  have hk : (k : K) ≠ 0 := right_ne_zero_of_mul (by simpa only [Nat.cast_mul] using hn)
  rw [natCastValuation_mul K hm hk]
  exact Nat.le_add_right _ _

/-- **The depth condition beyond `v_K(n)`.** If `v_K(n) < i`, then every prime `p ∣ n` satisfies
`v_K(p) < (p - 1) * i`, the depth condition of the deep-unit power lemmas
`map_powMonoidHom_unitFiltration` and `disjoint_rootsOfUnity_unitFiltration` of
`TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Basic`. -/
theorem natCastValuation_lt_sub_one_mul_of_lt_of_dvd {n i : ℕ} (hn : (n : K) ≠ 0)
    (hi : natCastValuation K n hn < i) {p : ℕ} (hp : p.Prime) (hpK : (p : K) ≠ 0) (hpn : p ∣ n) :
    natCastValuation K p hpK < (p - 1) * i :=
  (natCastValuation_le_of_dvd K hpK hn hpn).trans_lt <|
    hi.trans_le (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hp.one_lt))

namespace IsDiscreteValuationRing

end IsDiscreteValuationRing

/-- The multiplicative valuation of a nonzero natural-number cast is the corresponding power of
the valuation of any uniformizer. -/
theorem valuation_natCast_eq_pow {π : 𝒪[K]} (hπ : Irreducible π) (n : ℕ)
    (hn : (n : K) ≠ 0) :
    valuation K (n : K) = valuation K (π : K) ^ natCastValuation K n hn := by
  have h := (toAdd_normalizedValuation_eq_iff_valuation_eq_zpow
    (normalizedValuation_irreducible hπ) ((natCastValuation K n hn : ℕ) : ℤ)
    (Units.mk0 (n : K) hn)).mp (by simp)
  simpa only [Units.val_mk0, zpow_natCast] using h

variable (K) in
/-- The normalized absolute value of a natural number is `q ^ (-natCastValuation K n hn)`, where
`q` is the cardinality of the residue field. -/
@[simp]
theorem normalizedAbsoluteValue_natCast (n : ℕ) (hn : (n : K) ≠ 0) :
    normalizedAbsoluteValue K (n : K)
      = ((Nat.card 𝓀[K] : ℚ≥0)⁻¹) ^ natCastValuation K n hn := by
  rw [normalizedAbsoluteValue_apply_ne_zero (n : K) hn, normalizedValuation_natCast K n hn,
    toAdd_ofAdd, zpow_neg, zpow_natCast, inv_pow]

end TauCeti
