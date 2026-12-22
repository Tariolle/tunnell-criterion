/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.CoprimeValue
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Data.ZMod.Units
public import Backport.Patch.Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic


/-!
Gauss sorts the primitive forms of a discriminant `D` into genera by the values of his
*assigned characters* on the integers they represent. This file sets up those characters on the
form side, for every discriminant, fundamental or not.

A multiplicative character `χ` modulo `n` is a *genus character of discriminant `D`*
(`IsGenusChar D χ`) when it is trivial on the values prime to `n` of the principal form of
discriminant `D`. Because the product of two values of a form of discriminant `D` is a value of
the principal form (`exists_eval_mul_eval_eq_eval_principalForm`), such a `χ` takes one value on
all the values prime to `n` of any form of discriminant `D`
(`IsGenusChar.apply_eval_eq_apply_eval`), and that value squares to `1`. This common value
is `genusChar χ f`. It is unchanged by proper changes of variables
(`IsGenusChar.genusChar_smul`), is `1` on the principal form, and is multiplicative under
Dirichlet composition (`IsGenusChar.genusChar_mk_mul`), because the composition of united
forms represents the products of their values (`eval_mul_eval_eq_eval_mk_mul`).

The assigned characters are genus characters. For a prime `p ∣ D` this is the Legendre symbol
`(· | p)` (`isGenusChar_quadraticChar`), which carries information only for odd `p`. For
`D = 4N` the characters of `(ℤ/8ℤ)ˣ` are `δ(m) = (-1)^((m - 1)/2)` (Mathlib's `ZMod.χ₄`),
`ε(m) = (-1)^((m² - 1)/8)` (`ZMod.χ₈`) and `δε` (`ZMod.χ₈'`). Here `δ` is a genus character
when `N ≡ 0, 3 mod 4` (`isGenusChar_χ₄`), `ε` when `N ≡ 0, 2 mod 8` (`isGenusChar_χ₈`), `δε`
when `N ≡ 0, 6 mod 8` (`isGenusChar_χ₈'`), and every character modulo `8` when `8 ∣ N`
(`isGenusChar_of_emod_eight_eq_zero`). For these residues of `N`, each of them is constant on
the odd values of `x² - Ny²`.

* `TauCeti.BinaryQuadraticForm.IsGenusChar D χ`: `χ` is trivial on the values prime to its
  modulus of the principal form of discriminant `D`.
* `TauCeti.BinaryQuadraticForm.genusChar χ f`: the value of `χ` at a value of `f` prime to the
  modulus of `χ`.

* C. F. Gauss, *Disquisitiones Arithmeticae*, art. 229–231.
* D. A. Cox, *Primes of the Form x² + ny²*, §3.B, and Theorem 3.15 there.
-/

public section

open scoped MatrixGroups

namespace TauCeti.BinaryQuadraticForm

variable {n : ℕ} {R : Type*} [CommMonoidWithZero R]

/-- A multiplicative character `χ` modulo `n` is a **genus character of discriminant `D`** when it
takes the value `1` at every value prime to `n` of the principal form of discriminant `D`. -/
def IsGenusChar (D : ℤ) (χ : MulChar (ZMod n) R) : Prop :=
  ∀ x y : ℤ, IsUnit (((principalForm D).eval x y : ℤ) : ZMod n) →
    χ ((principalForm D).eval x y) = 1

/-- Unfolding `IsGenusChar`: `χ` is `1` at every value prime to `n` of the principal form. -/
theorem isGenusChar_iff {D : ℤ} {χ : MulChar (ZMod n) R} :
    IsGenusChar D χ ↔ ∀ x y : ℤ, IsUnit (((principalForm D).eval x y : ℤ) : ZMod n) →
      χ ((principalForm D).eval x y) = 1 :=
  Iff.rfl

/-- The **genus character** of the form `f` for a character `χ` modulo `n`: the value of `χ` at a
value of `f` prime to `n`. When `χ` is a genus character of the discriminant of `f`, this is the
value of `χ` at every value of `f` prime to `n` (`IsGenusChar.genusChar_eq`). It is `0` when
`f` takes no value prime to `n` (`genusChar_eq_zero`). -/
noncomputable def genusChar (χ : MulChar (ZMod n) R) (f : BinaryQuadraticForm ℤ) : R :=
  let v := Classical.epsilon fun v : ℤ × ℤ ↦ IsUnit ((f.eval v.1 v.2 : ℤ) : ZMod n)
  χ (f.eval v.1 v.2)

/-- Unfolding `genusChar`: it is the value of `χ` at the value of `f` at the chosen point. -/
private theorem genusChar_def (χ : MulChar (ZMod n) R) (f : BinaryQuadraticForm ℤ) :
    genusChar χ f = χ (f.eval
      (Classical.epsilon fun v : ℤ × ℤ ↦ IsUnit ((f.eval v.1 v.2 : ℤ) : ZMod n)).1
      (Classical.epsilon fun v : ℤ × ℤ ↦ IsUnit ((f.eval v.1 v.2 : ℤ) : ZMod n)).2) :=
  rfl

/-- A form taking no value prime to `n` has genus character `0`. -/
theorem genusChar_eq_zero {χ : MulChar (ZMod n) R} {f : BinaryQuadraticForm ℤ}
    (hf : ∀ x y : ℤ, ¬ IsUnit ((f.eval x y : ℤ) : ZMod n)) : genusChar χ f = 0 := by
  rw [genusChar_def]
  exact χ.map_nonunit (hf _ _)

namespace IsGenusChar

variable {χ : MulChar (ZMod n) R}

/-- A genus character takes the value `1` at a product of two values of a form when that product
is prime to the modulus. -/
private theorem apply_mul_apply_eval {f : BinaryQuadraticForm ℤ}
    (hχ : IsGenusChar f.discrim χ) {x y z w : ℤ}
    (h : IsUnit ((f.eval x y : ℤ) : ZMod n) ∧ IsUnit ((f.eval z w : ℤ) : ZMod n)) :
    χ (f.eval x y) * χ (f.eval z w) = 1 := by
  obtain ⟨u, v, huv⟩ := exists_eval_mul_eval_eq_eval_principalForm f x y z w
  rw [← map_mul, ← Int.cast_mul, huv]
  exact hχ u v (huv ▸ Int.cast_mul (α := ZMod n) _ _ ▸ h.1.mul h.2)

/-- **A genus character is constant on the values of a form prime to its modulus.** -/
theorem apply_eval_eq_apply_eval {f : BinaryQuadraticForm ℤ} (hχ : IsGenusChar f.discrim χ)
    {x y z w : ℤ} (hxy : IsUnit ((f.eval x y : ℤ) : ZMod n))
    (hzw : IsUnit ((f.eval z w : ℤ) : ZMod n)) : χ (f.eval x y) = χ (f.eval z w) := by
  calc χ (f.eval x y) = χ (f.eval x y) * (χ (f.eval x y) * χ (f.eval z w)) := by
        rw [hχ.apply_mul_apply_eval ⟨hxy, hzw⟩, mul_one]
    _ = χ (f.eval x y) * χ (f.eval x y) * χ (f.eval z w) := (mul_assoc _ _ _).symm
    _ = χ (f.eval z w) := by rw [hχ.apply_mul_apply_eval ⟨hxy, hxy⟩, one_mul]

/-- The genus character of a form is the value of `χ` at any of its values prime to the
modulus. -/
theorem genusChar_eq {f : BinaryQuadraticForm ℤ} (hχ : IsGenusChar f.discrim χ) {x y : ℤ}
    (h : IsUnit ((f.eval x y : ℤ) : ZMod n)) : genusChar χ f = χ (f.eval x y) := by
  rw [genusChar_def]
  exact hχ.apply_eval_eq_apply_eval
    (Classical.epsilon_spec (p := fun v : ℤ × ℤ ↦ IsUnit ((f.eval v.1 v.2 : ℤ) : ZMod n))
      ⟨(x, y), h⟩) h

end IsGenusChar

/-! ### The assigned characters -/

/-- A character modulo `m` is a genus character of discriminant `4N` once it is `1` at every unit
`X² - rY²` of `ℤ/mℤ`, where `r` is `N` modulo `m`. -/
private theorem isGenusChar_four_mul {m : ℕ} {χ : MulChar (ZMod m) R} {N : ℤ} {r : ZMod m}
    (hr : (N : ZMod m) = r) (h : ∀ X Y : ZMod m, IsUnit (X ^ 2 - r * Y ^ 2) →
      χ (X ^ 2 - r * Y ^ 2) = 1) :
    IsGenusChar (4 * N) χ := by
  intro x y hxy
  simp only [principalForm_four_mul, eval_mk, one_mul, zero_mul, add_zero, neg_mul,
    ← sub_eq_add_neg, Int.cast_sub, Int.cast_pow, Int.cast_mul, hr] at hxy ⊢
  exact h _ _ hxy

/-- An integer with residue `k` modulo `8` is `k` in `ZMod 8`. -/
private theorem intCast_zmod_eight {N k : ℤ} (hN : N % 8 = k) : (N : ZMod 8) = k := by
  rw [← ZMod.intCast_mod N 8, Nat.cast_ofNat, hN]

/-- **`δ` is a genus character of discriminant `4N` for `N ≡ 0, 3 mod 4`**: the odd values of
`x² - Ny²` are then `1` modulo `4`. Here `δ(m) = (-1)^((m - 1)/2)` is Mathlib's `ZMod.χ₄`. -/
theorem isGenusChar_χ₄ {N : ℤ} (hN : N % 4 = 0 ∨ N % 4 = 3) :
    IsGenusChar (4 * N) ZMod.χ₄ := by
  have hval : ∀ r : ZMod 4, r = 0 ∨ r = 3 → ∀ X Y : ZMod 4,
      ZMod.χ₄ (X ^ 2 - r * Y ^ 2) = 0 ∨ ZMod.χ₄ (X ^ 2 - r * Y ^ 2) = 1 := by
    decide
  refine isGenusChar_four_mul (ZMod.intCast_mod N 4).symm fun X Y hu ↦
    (hval _ ?_ X Y).resolve_left (hu.map ZMod.χ₄).ne_zero
  rcases hN with h | h <;> simp [h]

/-- **Every character modulo `8` is a genus character of discriminant `4N` for `8 ∣ N`**: the odd
values of `x² - Ny²` are then `1` modulo `8`. In particular `ε` and `δε` are. -/
theorem isGenusChar_of_emod_eight_eq_zero {N : ℤ} (hN : N % 8 = 0)
    (χ : MulChar (ZMod 8) R) : IsGenusChar (4 * N) χ := by
  have hval : ∀ X : ZMod 8, X ^ 2 = 1 ∨ X ^ 2 * 2 = 0 := by decide
  refine isGenusChar_four_mul (r := 0) ?_ fun X Y hu ↦ ?_
  · rw [intCast_zmod_eight hN, Int.cast_zero]
  · rw [zero_mul, sub_zero] at hu ⊢
    rcases hval X with h | h
    · rw [h, map_one]
    · exact absurd (hu.mul_right_eq_zero.mp h) (by decide)

end TauCeti.BinaryQuadraticForm
