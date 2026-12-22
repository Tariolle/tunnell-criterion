/-
Copyright (c) 2023 Arend Mellendijk and 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Arend Mellendijk, OpenAI Codex
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.PNat.Defs
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
public import Backport.Patch.Mathlib.Algebra.Squarefree.Basic


/-!
For `N ≠ 0`, the divisors `d` of `N` with `a = N + d` (respectively `a = N - d`) are at most one,
and such a divisor exists exactly when `N < a` and `a - N ∣ N` (respectively `a < N` and
`N - a ∣ a`).
These lemmas evaluate the corresponding indicator products (and sums) over `N.divisors`.

The products over divisors in this file are stated for commutative monoids (commutative groups
for quotients), and each lemma `Nat.prod_…` or `TauCeti.prod_…` has an additive form `Nat.sum_…`
or `TauCeti.sum_…`.

`Nat.prod_divisors_filter_dvd` reindexes divisors divisible by a fixed `m ∣ n` as `m` times
the divisors of `n / m`.

For `n ≠ 0`, `Nat.prod_divisorsAntidiagonal_ite_dvd` regroups a product over the factor pairs
`(a, b)` of `n`, restricted to `a ∣ m`, as a product over the divisors of `gcd(m, n)`.

`Int.mem_divisorsAntidiagonal_toNat` and `Int.prodMk_toNat_mem_divisorsAntidiagonal_toNat`
identify the pairs of `n.toNat.divisorsAntidiagonal`, for an integer `n`, with the factorisations
of `n` into two positive integers.

`Nat.prod_divisorsAntidiagonal_filter_div` evaluates quotients over the factor pairs with
strictly increasing factors. `Nat.injOn_add_divisorsAntidiagonal_filter_lt` and
`Int.isSquare_sq_sub_four_mul_iff_exists_mem_divisorsAntidiagonal` identify those factor pairs
by their sum and by a positive square discriminant.

`Int.card_divisors` counts the integer divisors of `z` as twice the natural divisors of `|z|`.

`Nat.card_divisors_le_two_mul_sqrt` bounds the number of divisors of `n` by `2 * Nat.sqrt n`,
pairing each divisor `d > √n` with `n / d`.

`Nat.card_divisors_mul_le` is the submultiplicativity `τ(a b) ≤ τ(a) τ(b)` of the number of
divisors, for all `a` and `b`.

`Nat.le_div_two_of_mem_properDivisors` bounds a proper divisor of `n` by `n / 2`. Hence
`Nat.pow_sub_two_mul_pow_div_two_le_of_le_sum_divisors`: if `q ^ n ≤ 1 + ∑_{d ∣ n} f d` and
`f d ≤ q ^ d` for the proper divisors `d`, then `q ^ n - 2 q ^ (n / 2) ≤ f n` with the subtraction
in `ℤ` and `n / 2` the natural-number quotient. Applied with
`f d = d · N_q(d)`, where `N_q(d)` is the number of monic irreducible polynomials of degree `d`
over `𝔽_q`, it bounds the degree-weighted count `n · N_q(n)` from below.

`Nat.prod_Ioc_prod_divisors` (and its additive form `Nat.sum_Ioc_sum_divisors`) regroups a
product over the divisors of `1, …, N` by divisor: `d` occurs `N / d` times.

For radical `P`, `Nat.pairwiseDisjoint_divisors_pow_filter_dvd` states that the families of
divisors of `d ^ M` divisible by `d` are pairwise disjoint as `d` ranges over the divisors of `P`.

`Nat.divisorsAntidiagonal_prime_pow` identifies the factor pairs of a prime power `p ^ k` with the
image of `Finset.antidiagonal k` under `(i, j) ↦ (p ^ i, p ^ j)`.

For coprime `m` and `n`, `Nat.Coprime.divisors_filter_pow_dvd_mul` splits the divisors `d` of
`m * n` with `d ^ k ∣ m * n` as products of the corresponding divisors of `m` and of `n`.

For `N ≠ 0`, `TauCeti.nontrivialDivisorEquiv` identifies divisors greater than one with the
subtype of `N.divisors` omitting the unit divisor. `TauCeti.pnatDvdEquivDivisors`,
`TauCeti.pnatMulDvdEquivSigma`, and `TauCeti.pnatMulDvdAndEquivSigma` identify positive divisors
`{M : ℕ+ // (M : ℕ) ∣ N}` with `N.divisors` and positive divisor pairs
`{p : ℕ+ × ℕ+ // (p.2 : ℕ) * p.1 ∣ N}` (and its filtered subtypes) with sigma types over
`(N / M).divisors`, providing `Fintype` instances on these subtypes and collapsing sums that
depend only on `M` to `#(N / M).divisors`-weighted divisor sums
(`TauCeti.sum_pnatMulDvd_eq_sum_card_divisors_smul`,
`TauCeti.sum_pnatMulDvdAnd_eq_sum_dite_card_divisors_smul`, and the product forms
`TauCeti.prod_pnatMulDvd_eq_prod_pow_card_divisors`,
`TauCeti.prod_pnatMulDvdAnd_eq_prod_dite_pow_card_divisors`).
-/

public section

namespace Nat

variable {M : Type*} [CommMonoid M]

/-- The factor pairs of a prime power `p ^ k` are the pairs `(p ^ i, p ^ j)` with `i + j = k`. -/
theorem divisorsAntidiagonal_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    letI ι : ℕ ↪ ℕ := ⟨(p ^ ·), Nat.pow_right_injective hp.one_lt⟩
    (p ^ k).divisorsAntidiagonal = (Finset.antidiagonal k).map (.prodMap ι ι) := by
  refine Finset.Subset.antisymm (fun ⟨a, b⟩ hab ↦ ?_)
    (Nat.antidiagonal_map_subset_divisorsAntidiagonal_pow hp.one_lt k)
  obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.mp hab
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro b hmul)
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro_left (p ^ i) hmul)
  rw [← pow_add] at hmul
  exact Finset.mem_map.mpr ⟨(i, j),
    Finset.mem_antidiagonal.mpr (Nat.pow_right_injective hp.one_lt hmul), rfl⟩

end Nat

namespace Int

variable {n : ℤ}

end Int

namespace TauCeti

open Finset

variable {N : ℕ} [NeZero N]



/-- Divisors greater than one correspond to positive divisors other than the unit divisor. -/
def nontrivialDivisorEquiv :
    {d : ℕ // 1 < d ∧ d ∣ N} ≃
      {d : N.divisors // d ≠ ⟨1, Nat.one_mem_divisors.mpr (NeZero.ne N)⟩} where
  toFun d := ⟨⟨d.val, Nat.mem_divisors.mpr ⟨d.property.2, NeZero.ne N⟩⟩,
    fun h ↦ by have := congrArg Subtype.val h; simp at this; omega⟩
  invFun d := ⟨d.val.val, by
    have hdpos := Nat.pos_of_mem_divisors d.val.property
    have hdne : d.val.val ≠ 1 := fun h ↦ d.property (Subtype.ext h)
    exact ⟨by omega, Nat.dvd_of_mem_divisors d.val.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The divisor equivalence preserves the underlying natural number. -/
@[simp]
theorem nontrivialDivisorEquiv_apply_val (d : {d : ℕ // 1 < d ∧ d ∣ N}) :
    (nontrivialDivisorEquiv d).val.val = d.val := by rfl

/-- The inverse divisor equivalence preserves the underlying natural number. -/
@[simp]
theorem nontrivialDivisorEquiv_symm_apply_val
    (d : {d : N.divisors // d ≠ ⟨1, Nat.one_mem_divisors.mpr (NeZero.ne N)⟩}) :
    (nontrivialDivisorEquiv.symm d).val = d.val.val := by rfl

end TauCeti

namespace Nat

open Finset

end Nat
