/-
Copyright 2025 The Formal Conjectures Authors.
The definitions congruentNumber, A, B, C and D are from
google-deepmind/formal-conjectures, FormalConjectures/Wikipedia/CongruentNumber.lean
(e688457d92e4b8e29c5b1d9929df72c01d00191a), licensed under Apache 2.0.
https://www.apache.org/licenses/LICENSE-2.0
The count comparisons below are new.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace CongruentNumber

def congruentNumber (n : ℕ) : Prop :=
  ∃ (a b c : ℚ), a ^ 2 + b ^ 2 = c ^ 2 ∧ n = (2⁻¹ : ℚ) * a * b

def A (n : ℕ) : Set (ℤ × ℤ × ℤ) := {(x, y, z) | n = 2 * x ^ 2 + y ^ 2 + 32 * z ^ 2}
def B (n : ℕ) : Set (ℤ × ℤ × ℤ) := {(x, y, z) | n = 2 * x ^ 2 + y ^ 2 + 8 * z ^ 2}
def C (n : ℕ) : Set (ℤ × ℤ × ℤ) := {(x, y, z) | n = 8 * x ^ 2 + 2 * y ^ 2 + 64 * z ^ 2}
def D (n : ℕ) : Set (ℤ × ℤ × ℤ) := {(x, y, z) | n = 8 * x ^ 2 + 2 * y ^ 2 + 16 * z ^ 2}

theorem congruentNumber_iff_area (n : ℕ) :
    congruentNumber n ↔ ∃ a b c : ℚ, a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = n := by
  have h (a b : ℚ) : a * b / 2 = (2⁻¹ : ℚ) * a * b := by ring
  simp only [congruentNumber, h, eq_comm (a := (n : ℚ))]

/- The workshop counts ordered, signed triples, with the coefficient of x² equal
to one. The Formal Conjectures variables x and y occur in the opposite order. -/
noncomputable def representations (k : ℕ) (u : ℤ) (n : ℕ) : ℤ :=
  ∑ᶠ v ∈ {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * k * v.2.1 ^ 2 + u * v.2.2 ^ 2 = n}, (1 : ℤ)

private theorem count_swap (s : Set (ℤ × ℤ × ℤ)) (k : ℕ) (u : ℤ) (n : ℕ)
    (h : ∀ x y z : ℤ, (x, y, z) ∈ s ↔ y ^ 2 + 2 * k * x ^ 2 + u * z ^ 2 = n) :
    representations k u n = (s.ncard : ℤ) := by
  let t := {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * k * v.2.1 ^ 2 + u * v.2.2 ^ 2 = n}
  have e : s.ncard = t.ncard := by
    refine Set.ncard_congr (fun v _ => (v.2.1, v.1, v.2.2)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ hv
      exact (h x y z).mp hv
    · rintro ⟨x, y, z⟩ ⟨a, b, c⟩ _ _ he
      exact congrArg (fun v : ℤ × ℤ × ℤ => (v.2.1, v.1, v.2.2)) he
    · rintro ⟨x, y, z⟩ hv
      exact ⟨(y, x, z), (h y x z).mpr hv, rfl⟩
  change (∑ᶠ _ ∈ t, (1 : ℤ)) = _
  rw [e]
  obtain ht | ht := t.finite_or_infinite
  · rw [finsum_mem_eq_finite_toFinset_sum _ ht, Set.ncard_eq_toFinset_card t ht]
    simp
  · rw [ht.ncard, Nat.cast_zero]
    apply finsum_mem_eq_zero_of_infinite
    simpa [Function.support] using ht

theorem odd_balance (n : ℕ) :
    2 * (A n).ncard = (B n).ncard ↔
      representations 1 8 n = 2 * representations 1 32 n := by
  have ha := count_swap (A n) 1 32 n (by
    intro x y z
    simp only [A, Set.mem_setOf_eq, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    constructor <;> intro h <;> linarith)
  have hb := count_swap (B n) 1 8 n (by
    intro x y z
    simp only [B, Set.mem_setOf_eq, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    constructor <;> intro h <;> linarith)
  rw [ha, hb]
  omega

theorem even_balance (m : ℕ) :
    2 * (C (2 * m)).ncard = (D (2 * m)).ncard ↔
      representations 2 8 m = 2 * representations 2 32 m := by
  have hc := count_swap (C (2 * m)) 2 32 m (by
    intro x y z
    simp only [C, Set.mem_setOf_eq, Nat.cast_mul, Nat.cast_ofNat]
    constructor <;> intro h <;> linarith)
  have hd := count_swap (D (2 * m)) 2 8 m (by
    intro x y z
    simp only [D, Set.mem_setOf_eq, Nat.cast_mul, Nat.cast_ofNat]
    constructor <;> intro h <;> linarith)
  rw [hc, hd]
  omega

end CongruentNumber
