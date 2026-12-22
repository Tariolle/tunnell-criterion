/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Squarefree
public import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Basic
public import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Even
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Prime.Defs
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic


/-!
The **prime discriminants** are the fundamental discriminants divisible by exactly one prime:
the three even ones `-4`, `8`, `-8`, and `p* = (-1)^((p - 1) / 2) p` for odd primes `p`.
Classically, every fundamental discriminant is a product of pairwise coprime prime
discriminants, which is how genus theory attaches a quadratic character to each prime dividing
it; see D. A. Cox, *Primes of the Form x² + ny²*, and F. Lemmermeyer, *Reciprocity Laws*.

The odd and even cases are developed separately in
`TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Basic` and
`TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Even`. This file combines them into one
predicate, one radicand map, and one map to the underlying rational prime, together with the
divisibility and coprimality facts used to multiply prime discriminants together.

For an odd prime discriminant the radicand is the discriminant itself. For an even prime
discriminant `D ∈ {-4, 8, -8}`, the radicand is `D / 4`, so the three even cases give
`-1`, `2`, and `-2`. In both cases `D` and its radicand differ by a square factor, so they
generate the same quadratic field `ℚ(√D)`.

* `TauCeti.Multiquadratic.IsPrimeDiscriminant`: the union of the even prime discriminants and
  odd prime discriminants.
* `TauCeti.Multiquadratic.IsPrimeDiscriminant.mod_four_eq_one` and
  `TauCeti.Multiquadratic.prod_primeDiscriminant_mod_four_eq_one`: odd prime discriminants
  and their products are `1` modulo `4`.
* `TauCeti.Multiquadratic.prod_erase_primeDiscriminant_mod_four_eq_one`: erasing the unique
  even member leaves a product congruent to `1` modulo `4`.
* `TauCeti.Multiquadratic.primeDiscriminantRadicand`: the associated squarefree integer
  radicand.
* `TauCeti.Multiquadratic.dvd_primeDiscriminant_iff_dvd_radicand`: away from `2`, an integer
  and its associated radicand have the same prime divisors.
* `TauCeti.Multiquadratic.squarefree_primeDiscriminantRadicand`: the associated radicand is
  squarefree.
* `TauCeti.Multiquadratic.not_isSquare_primeDiscriminantRadicand_rat`: the associated rational
  radicand is not a square.
* `TauCeti.Multiquadratic.primeDiscriminantPrime`: the single rational prime lying under a prime
  discriminant, with `TauCeti.Multiquadratic.natCast_dvd_primeDiscriminant_iff` saying that it is
  the only prime divisor.
* `TauCeti.Multiquadratic.isCoprime_primeDiscriminant_of_ne_of_not_both_even`: distinct prime
  discriminants are coprime, unless both are even.
* `TauCeti.Multiquadratic.lcm_natAbs_eq_natAbs_prod_of_forall_isPrimeDiscriminant_of_not_both_even`:
  for prime discriminants with at most one even member, the least common multiple of their
  absolute values is that of their product.
* `TauCeti.Multiquadratic.prod_ne_zero_of_forall_isPrimeDiscriminant` and
  `TauCeti.Multiquadratic.neZero_natAbs_prod_of_forall_isPrimeDiscriminant`: a product of prime
  discriminants is nonzero, so its absolute value is a legitimate Dirichlet character level.
-/

public section

namespace TauCeti.Multiquadratic

/-- The prime discriminants: the even prime discriminants `-4`, `8`, `-8`, together with
the odd prime discriminants `p*` for odd natural primes `p`. -/
def IsPrimeDiscriminant (D : ℤ) : Prop :=
  IsEvenPrimeDiscriminant D ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ D = oddPrimeDiscriminant p

/-- The defining disjunction for `IsPrimeDiscriminant`. -/
theorem isPrimeDiscriminant_iff {D : ℤ} :
    IsPrimeDiscriminant D ↔
      IsEvenPrimeDiscriminant D ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ D = oddPrimeDiscriminant p :=
  Iff.rfl

/-- Every even prime discriminant is a prime discriminant. -/
theorem IsEvenPrimeDiscriminant.isPrimeDiscriminant {D : ℤ} (hD : IsEvenPrimeDiscriminant D) :
    IsPrimeDiscriminant D :=
  Or.inl hD

/-- The discriminant `-4` is a prime discriminant. -/
@[simp] theorem isPrimeDiscriminant_neg_four :
    IsPrimeDiscriminant (-4) :=
  isEvenPrimeDiscriminant_neg_four.isPrimeDiscriminant

/-- The discriminant `8` is a prime discriminant. -/
@[simp] theorem isPrimeDiscriminant_eight :
    IsPrimeDiscriminant 8 :=
  isEvenPrimeDiscriminant_eight.isPrimeDiscriminant

/-- The discriminant `-8` is a prime discriminant. -/
@[simp] theorem isPrimeDiscriminant_neg_eight :
    IsPrimeDiscriminant (-8) :=
  isEvenPrimeDiscriminant_neg_eight.isPrimeDiscriminant

/-- The odd prime discriminant attached to an odd natural prime is a prime discriminant. -/
theorem isPrimeDiscriminant_oddPrimeDiscriminant {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    IsPrimeDiscriminant (oddPrimeDiscriminant p) :=
  Or.inr ⟨p, hp, hodd, rfl⟩

/-- A prime discriminant other than `-4`, `8`, `-8` is congruent to `1` modulo `4`: it is the
odd prime discriminant `p*`. -/
theorem IsPrimeDiscriminant.mod_four_eq_one {P : ℤ} (hP : IsPrimeDiscriminant P)
    (hne : ¬ IsEvenPrimeDiscriminant P) : P % 4 = 1 := by
  rcases isPrimeDiscriminant_iff.mp hP with hev | ⟨_p, _hp, hodd, rfl⟩
  · exact absurd hev hne
  · exact oddPrimeDiscriminant_mod_four_eq_one_iff.mpr hodd

/-- A product of odd prime discriminants is congruent to `1` modulo `4`. -/
theorem prod_primeDiscriminant_mod_four_eq_one {s : Finset ℤ}
    (hs : ∀ P ∈ s, IsPrimeDiscriminant P) (hne : ∀ P ∈ s, ¬ IsEvenPrimeDiscriminant P) :
    (∏ P ∈ s, P) % 4 = 1 :=
  Finset.prod_induction _ (fun x => x % 4 = 1)
    (fun x y hx hy => by
      have h := Int.mul_emod x y 4
      rw [hx, hy] at h
      simpa using h)
    (by norm_num) fun P hP => (hs P hP).mod_four_eq_one (hne P hP)

/-- Erasing the unique even member of a finite set of prime discriminants leaves a product
congruent to `1` modulo `4`. -/
theorem prod_erase_primeDiscriminant_mod_four_eq_one {s : Finset ℤ}
    (hs : ∀ P ∈ s, IsPrimeDiscriminant P)
    (heven : ∀ P ∈ s, ∀ Q ∈ s, IsEvenPrimeDiscriminant P → IsEvenPrimeDiscriminant Q → P = Q)
    {P : ℤ} (hP : P ∈ s) (hPeven : IsEvenPrimeDiscriminant P) :
    (∏ Q ∈ s.erase P, Q) % 4 = 1 :=
  prod_primeDiscriminant_mod_four_eq_one
    (fun Q hQ => hs Q (Finset.mem_of_mem_erase hQ))
    (fun Q hQ hQeven => Finset.ne_of_mem_erase hQ
      (heven Q (Finset.mem_of_mem_erase hQ) P hP hQeven hPeven))

/-- The absolute value of a prime discriminant is greater than one. -/
theorem IsPrimeDiscriminant.one_lt_natAbs {D : ℤ} (hD : IsPrimeDiscriminant D) :
    1 < D.natAbs := by
  rcases isPrimeDiscriminant_iff.mp hD with hD | ⟨p, hp, _, rfl⟩
  · rcases hD with rfl | rfl | rfl <;> norm_num
  · rw [oddPrimeDiscriminant_natAbs]
    exact hp.one_lt

/-- An odd prime discriminant is not one of the even prime discriminants. -/
theorem not_isEvenPrimeDiscriminant_oddPrimeDiscriminant {p : ℕ} (hodd : Odd p) :
    ¬ IsEvenPrimeDiscriminant (oddPrimeDiscriminant p) := by
  intro hD
  have hp_ne_four : p ≠ 4 := by
    intro hp4
    have hodd4 : Odd 4 := hp4 ▸ hodd
    rcases hodd4 with ⟨k, hk⟩
    omega
  have hp_ne_eight : p ≠ 8 := by
    intro hp8
    have hodd8 : Odd 8 := hp8 ▸ hodd
    rcases hodd8 with ⟨k, hk⟩
    omega
  rcases hD with hD | hD | hD
  · have hnat : p = 4 := by
      simpa [oddPrimeDiscriminant_natAbs] using congrArg Int.natAbs hD
    exact hp_ne_four hnat
  · have hnat : p = 8 := by
      simpa [oddPrimeDiscriminant_natAbs] using congrArg Int.natAbs hD
    exact hp_ne_eight hnat
  · have hnat : p = 8 := by
      simpa [oddPrimeDiscriminant_natAbs] using congrArg Int.natAbs hD
    exact hp_ne_eight hnat

/-- The squarefree radicand attached to a prime discriminant. In the even cases this divides by
`4`; in the odd cases the discriminant is already squarefree and is used as its own radicand. -/
@[expose] def primeDiscriminantRadicand (D : ℤ) : ℤ :=
  if D = -4 ∨ D = 8 ∨ D = -8 then evenPrimeDiscriminantRadicand D else D

/-- The prime-discriminant radicand of `-4` is `-1`. -/
theorem primeDiscriminantRadicand_neg_four :
    primeDiscriminantRadicand (-4) = -1 := by
  simp [primeDiscriminantRadicand]

/-- The radicand attached to an even prime discriminant is its even-prime radicand. -/
@[simp]
theorem primeDiscriminantRadicand_of_isEvenPrimeDiscriminant {D : ℤ}
    (hD : IsEvenPrimeDiscriminant D) :
    primeDiscriminantRadicand D = evenPrimeDiscriminantRadicand D := by
  rcases hD with rfl | rfl | rfl <;> simp [primeDiscriminantRadicand]

/-- The radicand attached to an odd prime discriminant is the discriminant itself. -/
@[simp]
theorem primeDiscriminantRadicand_oddPrimeDiscriminant {p : ℕ} (hodd : Odd p) :
    primeDiscriminantRadicand (oddPrimeDiscriminant p) = oddPrimeDiscriminant p := by
  have hnot : ¬ (oddPrimeDiscriminant p = -4 ∨
      oddPrimeDiscriminant p = 8 ∨ oddPrimeDiscriminant p = -8) := by
    simpa [IsEvenPrimeDiscriminant] using not_isEvenPrimeDiscriminant_oddPrimeDiscriminant hodd
  simp [primeDiscriminantRadicand, hnot]

variable {q : ℕ} [Fact q.Prime]

/-- The radicand attached to a prime discriminant is squarefree. -/
theorem squarefree_primeDiscriminantRadicand {D : ℤ} (hD : IsPrimeDiscriminant D) :
    Squarefree (primeDiscriminantRadicand D) := by
  rcases hD with hD | ⟨p, hp, hodd, rfl⟩
  · rw [primeDiscriminantRadicand_of_isEvenPrimeDiscriminant hD]
    exact squarefree_evenPrimeDiscriminantRadicand hD
  · rw [primeDiscriminantRadicand_oddPrimeDiscriminant hodd]
    exact squarefree_oddPrimeDiscriminant_iff.mpr hp.squarefree

/-! ### The prime under a prime discriminant

A prime discriminant is, up to sign, a power of a single rational prime: `p` for the odd prime
discriminant `p*`, and `2` for each of `-4`, `8`, `-8`. That prime is the one ramifying in the
quadratic field the discriminant belongs to, so the map below is what turns a prime-discriminant
factorization of a fundamental discriminant into the list of ramified primes. -/

/-- The rational prime lying under a prime discriminant `D`, when `IsPrimeDiscriminant D`: `p` for
the odd prime discriminant `p*`, and `2` for the even prime discriminants `-4`, `8`, `-8`. That the
value really is prime under that hypothesis is `prime_primeDiscriminantPrime`.

The definition is total: on an integer that is not a prime discriminant it returns the junk value
`D.natAbs` (unless `D` is one of `-4`, `8`, `-8`), which need not be prime — for instance
`primeDiscriminantPrime 9 = 9`. -/
def primeDiscriminantPrime (D : ℤ) : ℕ :=
  if D = -4 ∨ D = 8 ∨ D = -8 then 2 else D.natAbs

/-- The prime under an even prime discriminant is `2`. -/
@[simp]
theorem primeDiscriminantPrime_of_isEvenPrimeDiscriminant {D : ℤ}
    (hD : IsEvenPrimeDiscriminant D) : primeDiscriminantPrime D = 2 := by
  rcases hD with rfl | rfl | rfl <;> simp [primeDiscriminantPrime]

/-- The prime under the odd prime discriminant `p*` is `p`. -/
@[simp]
theorem primeDiscriminantPrime_oddPrimeDiscriminant {p : ℕ} (hodd : Odd p) :
    primeDiscriminantPrime (oddPrimeDiscriminant p) = p := by
  have hnot : ¬ (oddPrimeDiscriminant p = -4 ∨
      oddPrimeDiscriminant p = 8 ∨ oddPrimeDiscriminant p = -8) := by
    simpa [IsEvenPrimeDiscriminant] using not_isEvenPrimeDiscriminant_oddPrimeDiscriminant hodd
  simp [primeDiscriminantPrime, hnot]

/-- The prime under a prime discriminant is a natural prime. -/
theorem prime_primeDiscriminantPrime {D : ℤ} (hD : IsPrimeDiscriminant D) :
    (primeDiscriminantPrime D).Prime := by
  rcases hD with hev | ⟨p, hp, hodd, rfl⟩
  · rw [primeDiscriminantPrime_of_isEvenPrimeDiscriminant hev]
    exact Nat.prime_two
  · rwa [primeDiscriminantPrime_oddPrimeDiscriminant hodd]

/-- The natural number `primeDiscriminantPrime D` divides `D`, for every integer `D`; for a prime
discriminant it is the prime under `D`, and otherwise it is `D.natAbs`. -/
theorem primeDiscriminantPrime_dvd (D : ℤ) : (primeDiscriminantPrime D : ℤ) ∣ D := by
  by_cases hev : IsEvenPrimeDiscriminant D
  · rw [primeDiscriminantPrime_of_isEvenPrimeDiscriminant hev]
    simpa using two_dvd_evenPrimeDiscriminant hev
  · have : ¬ (D = -4 ∨ D = 8 ∨ D = -8) := hev
    simp [primeDiscriminantPrime, this]

/-- **A prime discriminant has exactly one prime divisor.** A natural prime divides a prime
discriminant precisely when it is the prime under it. This is what makes the prime-discriminant
factorization of a fundamental discriminant a list of ramified primes without repetition. -/
theorem natCast_dvd_primeDiscriminant_iff {D : ℤ} (hD : IsPrimeDiscriminant D) {p : ℕ}
    (hp : p.Prime) : (p : ℤ) ∣ D ↔ p = primeDiscriminantPrime D := by
  refine ⟨fun hdvd => ?_, fun h => h ▸ primeDiscriminantPrime_dvd D⟩
  rcases hD with hev | ⟨r, hr, hodd, rfl⟩
  · rw [primeDiscriminantPrime_of_isEvenPrimeDiscriminant hev]
    have hd8 : D ∣ (8 : ℤ) := by
      rcases hev with rfl | rfl | rfl
      · exact ⟨-2, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
    have hdvd8 : (p : ℤ) ∣ ((2 ^ 3 : ℕ) : ℤ) := by
      simpa using hdvd.trans hd8
    exact Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two (Int.natCast_dvd_natCast.mp hdvd8)
  · rw [primeDiscriminantPrime_oddPrimeDiscriminant hodd]
    rw [dvd_oddPrimeDiscriminant_iff] at hdvd
    exact (Nat.prime_dvd_prime_iff_eq hp hr).mp (Int.natCast_dvd_natCast.mp hdvd)

/-- **The prime under a prime discriminant determines it**, provided the two discriminants are not
two distinct even prime discriminants (all three of which lie over `2`). -/
theorem eq_of_primeDiscriminantPrime_eq {D E : ℤ} (hD : IsPrimeDiscriminant D)
    (hE : IsPrimeDiscriminant E)
    (heven : IsEvenPrimeDiscriminant D → IsEvenPrimeDiscriminant E → D = E)
    (h : primeDiscriminantPrime D = primeDiscriminantPrime E) : D = E := by
  rcases hD with hevD | ⟨p, _hp, hpodd, rfl⟩ <;> rcases hE with hevE | ⟨r, _hr, hrodd, rfl⟩
  · exact heven hevD hevE
  · rw [primeDiscriminantPrime_of_isEvenPrimeDiscriminant hevD,
      primeDiscriminantPrime_oddPrimeDiscriminant hrodd] at h
    rcases hrodd with ⟨k, hk⟩
    omega
  · rw [primeDiscriminantPrime_oddPrimeDiscriminant hpodd,
      primeDiscriminantPrime_of_isEvenPrimeDiscriminant hevE] at h
    rcases hpodd with ⟨k, hk⟩
    omega
  · rw [primeDiscriminantPrime_oddPrimeDiscriminant hpodd,
      primeDiscriminantPrime_oddPrimeDiscriminant hrodd] at h
    rw [h]

/-- `primeDiscriminantPrime` is injective on a set of prime discriminants containing at most one
even prime discriminant. -/
theorem injOn_primeDiscriminantPrime {s : Set ℤ} (hs : ∀ D ∈ s, IsPrimeDiscriminant D)
    (heven : ∀ D ∈ s, ∀ E ∈ s, IsEvenPrimeDiscriminant D → IsEvenPrimeDiscriminant E → D = E) :
    Set.InjOn primeDiscriminantPrime s :=
  fun D hD E hE h => eq_of_primeDiscriminantPrime_eq (hs D hD) (hs E hE) (heven D hD E hE) h

/-- A prime discriminant is nonzero. -/
theorem IsPrimeDiscriminant.ne_zero {D : ℤ} (hD : IsPrimeDiscriminant D) : D ≠ 0 := by
  rcases isPrimeDiscriminant_iff.mp hD with hev | ⟨p, hp, _, rfl⟩
  · rcases hev with rfl | rfl | rfl <;> norm_num
  · exact oddPrimeDiscriminant_ne_zero.mpr hp.ne_zero

/-- A product of prime discriminants is nonzero. -/
theorem prod_ne_zero_of_forall_isPrimeDiscriminant {s : Finset ℤ}
    (hs : ∀ P ∈ s, IsPrimeDiscriminant P) : ∏ P ∈ s, P ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun P hP ↦ (hs P hP).ne_zero

/-- A product of the absolute values of prime discriminants is nonzero. -/
theorem prod_natAbs_ne_zero_of_forall_isPrimeDiscriminant {s : Finset ℤ}
    (hs : ∀ P ∈ s, IsPrimeDiscriminant P) : ∏ P ∈ s, P.natAbs ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun P hP ↦ Int.natAbs_ne_zero.mpr (hs P hP).ne_zero

/-- The absolute value of a product of prime discriminants is a nonzero level. -/
theorem neZero_natAbs_prod_of_forall_isPrimeDiscriminant {s : Finset ℤ}
    (hs : ∀ P ∈ s, IsPrimeDiscriminant P) : NeZero (∏ P ∈ s, P).natAbs :=
  ⟨Int.natAbs_ne_zero.mpr (prod_ne_zero_of_forall_isPrimeDiscriminant hs)⟩

/-- An even prime discriminant is coprime to every odd prime discriminant. -/
theorem isCoprime_evenPrimeDiscriminant_oddPrimeDiscriminant {D : ℤ} {p : ℕ}
    (hD : IsEvenPrimeDiscriminant D) (hp : Odd p) :
    IsCoprime D (oddPrimeDiscriminant p) := by
  rw [Int.isCoprime_iff_nat_coprime, oddPrimeDiscriminant_natAbs]
  rcases hD with rfl | rfl | rfl
  · exact hp.coprime_two_left.pow_left 2
  · exact hp.coprime_two_left.pow_left 3
  · exact hp.coprime_two_left.pow_left 3

/-- **Distinct prime discriminants are coprime**, provided they are not two distinct even prime
discriminants; the proviso is necessary, since `-4`, `8` and `-8` all lie over `2`. -/
theorem isCoprime_primeDiscriminant_of_ne_of_not_both_even {D E : ℤ}
    (hD : IsPrimeDiscriminant D) (hE : IsPrimeDiscriminant E) (hne : D ≠ E)
    (heven : ¬ (IsEvenPrimeDiscriminant D ∧ IsEvenPrimeDiscriminant E)) : IsCoprime D E := by
  rcases isPrimeDiscriminant_iff.mp hD with hDeven | ⟨p, hp, hpodd, rfl⟩
  · rcases isPrimeDiscriminant_iff.mp hE with hEeven | ⟨q, _hq, hqodd, rfl⟩
    · exact (heven ⟨hDeven, hEeven⟩).elim
    · exact isCoprime_evenPrimeDiscriminant_oddPrimeDiscriminant hDeven hqodd
  · rcases isPrimeDiscriminant_iff.mp hE with hEeven | ⟨q, hq, _hqodd, rfl⟩
    · exact (isCoprime_evenPrimeDiscriminant_oddPrimeDiscriminant hEeven hpodd).symm
    · rw [Int.isCoprime_iff_nat_coprime, oddPrimeDiscriminant_natAbs,
        oddPrimeDiscriminant_natAbs]
      exact (Nat.coprime_primes hp hq).mpr fun hpq => hne (by rw [hpq])

end TauCeti.Multiquadratic
