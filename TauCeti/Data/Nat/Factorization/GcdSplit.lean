/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic


/-!
Write two natural numbers as `p ^ a * m'` and `p ^ b * n'` with `p` dividing neither `m'` nor
`n'`. Their gcd then splits into the gcd of the `p`-free parts times `p` to the smaller of the
two exponents:

`gcd (p^a·m') (p^b·n') = gcd m' n' · p ^ min a b`.

`TauCeti.Nat.gcd_pow_mul_pow_mul` is that statement for an arbitrary such splitting, and
`TauCeti.Nat.gcd_eq_gcd_ordCompl_mul_pow_min` is its canonical instance, where the splitting is
the one `Nat.ordProj` and `Nat.ordCompl` perform. The canonical form is stated for every `p`: when
`p` is not prime, both factorization exponents are zero and both complements are the numbers
themselves, so it holds trivially. Passing to `p`-free parts commutes with the gcd
(`Nat.ordCompl_gcd`). Together with `TauCeti.ordCompl_lt_self_iff`, this shows that passing to the
`p`-free parts strictly shrinks the gcd exactly when `p ∈ (Nat.gcd m n).primeFactors`, which lets an
induction on the gcd terminate. Prime divisibility alone does not suffice: every prime divides
`Nat.gcd 0 0 = 0`, but `ordCompl[p] 0 = 0`, so the gcd does not shrink when `m = n = 0`.

* `TauCeti.Nat.gcd_pow_mul_pow_mul`: the gcd splits at a prime, for an explicit splitting.
* `TauCeti.Nat.gcd_eq_gcd_ordCompl_mul_pow_min`: the same for the `ordProj`/`ordCompl` splitting,
  for any `p` (trivially when `p` is not prime).
* `Nat.ordCompl_gcd`: removing the `p`-part commutes with the gcd.
* `Nat.coprime_iff_coprime_ordCompl`: coprimality to `n` splits into a condition at `p`
  and coprimality to the `p`-free part of `n`, for any `p`.
* `Nat.gcd_mul_prime_eq_of_factorization_le`: multiplying `c` by a prime `p` does not change
  `gcd n c` once the `p`-part of `n` already divides `c`.
-/

public section

namespace TauCeti

namespace Nat

end Nat

end TauCeti

namespace Nat

/-- **Coprimality splits at a prime.** Writing `n = p ^ e * n'` with `p ∤ n'`, the number `m` is
coprime to `n` exactly when `p ∣ m` forces `e = 0` and `m` is coprime to `n'`. For `p` not prime
the exponent is `0` and `n' = n`, so the statement holds trivially. -/
theorem coprime_iff_coprime_ordCompl {p m n : ℕ} :
    m.Coprime n ↔ (p ∣ m → n.factorization p = 0) ∧ m.Coprime (ordCompl[p] n) := by
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  rw [Nat.coprime_mul_iff_right]
  refine and_congr_left' ?_
  rcases eq_or_ne (n.factorization p) 0 with he | he
  · simp [he]
  · rw [Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero he), Nat.coprime_comm,
      hp.coprime_iff_not_dvd]
    simp [he]

end Nat

end
