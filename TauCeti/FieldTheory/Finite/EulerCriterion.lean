/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic


/-!
Let `F` be a finite field with `q` elements and `n ∣ q - 1`. A nonzero `a ∈ F` is an `n`-th power
exactly when `a ^ ((q - 1) / n) = 1`. At `n = 2` this is Mathlib's `FiniteField.isSquare_iff`
(in odd characteristic).

In a finite extension `F'/F` of finite fields of degree `d = [F' : F]`, the Euler exponent
factors as `(#F' - 1) / n = ((q - 1) / n) * ((#F' - 1) / (q - 1))`. Since raising to the power
`(#F' - 1) / (q - 1)` is the field norm `Algebra.norm F` (`FiniteField.algebraMap_norm_eq_pow`),
whose restriction to `F` is the `d`-th power map (`Algebra.norm_algebraMap`), we obtain
`a ^ ((#F' - 1) / n) = (a ^ ((q - 1) / n)) ^ d` in `F'`. For a prime `p`, an element `a ∈ F`
therefore becomes a `p`-th power in `F'` if and only if either `a` is already a `p`-th power in `F`
or `p ∣ [F' : F]`. At `p = 2` this gives the squareness criterion: `r ∈ F` is a square in `F'` if
and only if `r` is a square in `F` or `[F' : F]` is even (in all characteristics, including
characteristic two where every element is already a square).

* `TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one`: Euler's criterion for
  `n`-th powers in a finite field.
* `TauCeti.FiniteField.pow_card_div_two_eq_neg_one`: a nonsquare `r` satisfies
  `r ^ (#F / 2) = -1`.
* `TauCeti.FiniteField.algebraMap_pow_card_sub_one_div`: for `n ∣ #F - 1`, raising `a ∈ F` to the
  Euler exponent `(#F' - 1) / n` in a finite extension `F'/F` agrees with raising
  `a ^ ((#F - 1) / n)` to the extension degree `[F' : F]`.
* `TauCeti.FiniteField.exists_pow_eq_algebraMap_iff_pow_finrank_eq_one`: Euler's criterion in a
  finite field extension.
* `TauCeti.FiniteField.norm_eq_one_iff_exists_pow_eq`: in a finite extension `F'/F`, the nonzero
  elements of norm `1` are exactly the `(#F - 1)`-th powers (Hilbert's Theorem 90 for finite
  fields).
* `TauCeti.FiniteField.exists_pow_eq_algebraMap_iff`: for a prime `p`, `a ∈ F` is a `p`-th power
  in `F'` if and only if `a` is a `p`-th power in `F` or `p ∣ [F' : F]`.
* `TauCeti.FiniteField.isSquare_algebraMap_iff` and
  `TauCeti.FiniteField.not_isSquare_algebraMap_iff`: `r ∈ F` is a square in `F'` if and only if
  `r` is a square in `F` or `[F' : F]` is even.
-/

public section

namespace TauCeti.FiniteField

/-- **Euler's criterion in a finite field.** If `n ∣ #F - 1`, then a nonzero `a ∈ F` is an `n`-th
power exactly when `a ^ ((#F - 1) / n) = 1`. -/
theorem exists_pow_eq_iff_pow_card_sub_one_div_eq_one {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hn : n ∣ Nat.card F - 1) {a : F} (ha : a ≠ 0) :
    (∃ b, b ^ n = a) ↔ a ^ ((Nat.card F - 1) / n) = 1 := by
  have hcard : Nat.card Fˣ = Nat.card F - 1 := Nat.card_units _
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := Finite.one_lt_card (α := F)
    have := Nat.eq_zero_of_zero_dvd hn
    omega
  -- Euler's criterion in the cyclic group `Fˣ` of order `#F - 1`.
  have h := IsCyclic.mem_range_powMonoidHom_iff n (Units.mk0 _ ha)
  rw [hcard, Nat.gcd_eq_right hn, ← Units.val_eq_one, Units.val_pow_eq_pow_val, Units.val_mk0] at h
  rw [← h]
  constructor
  · rintro ⟨b, hb⟩
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact ha (by rw [← hb, zero_pow hn0])
    exact ⟨Units.mk0 b hb0, Units.ext (by simp [hb])⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, by simpa using congrArg Units.val hb⟩

/-! ### Powers and squares in finite field extensions -/

section Extension

variable {F F' : Type*} [Field F] [Field F'] [Finite F'] [Algebra F F']

end Extension

end TauCeti.FiniteField
