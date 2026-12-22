/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Basic
import Mathlib.NumberTheory.Multiplicity
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum


/-!
Let `φ` be a ring endomorphism of a commutative ring `R` that lifts the `q`-th power map modulo
an element `c`, in the sense that `c ∣ φ a - a ^ q` for every `a`. The typical case is a lift of
the Frobenius of `R / p R`, for a prime `p`, with `c = p` and `q = p`. Then the `i`-th iterate of
`φ` lifts the `q ^ i`-th power map modulo `c`. This is the congruence `σⁱ(a) ≡ a ^ (pⁱ)` modulo
`p` used in integrality arguments for Hazewinkel's functional equation.

Similarly, if `φ` sends a single element `q` exactly to `q ^ p`, as the Frobenius lift of the
`q`-de Rham prism does, then `φˢ` sends `q` to `q ^ p ^ s`.

When moreover `c` divides `q`, raising to `q`-th powers improves a congruence modulo `c` by one
power of `c`: `a ≡ b` modulo `c` gives `a ^ q ^ k ≡ b ^ q ^ k` modulo `c ^ (k + 1)`. For a lift
`φ` this turns the congruence `φ a ≡ a ^ q` into `(φ a) ^ q ^ k ≡ a ^ q ^ (k + 1)` modulo
`c ^ (k + 1)`, which is what makes ghost components of Witt-type vectors compatible with `φ`.

* `TauCeti.pow_apply_of_apply_eq_pow`: if `φ q = q ^ p` exactly, then `φˢ q = q ^ p ^ s`.
* `TauCeti.dvd_pow_apply_sub_pow_pow`: if `c ∣ φ a - a ^ q` for all `a`, then
  `c ∣ φⁱ a - a ^ q ^ i`.
* `TauCeti.pow_factorization_succ_dvd_pow_sub_pow`: if `p ∣ u - v`, then
  `p ^ (m.factorization p + 1) ∣ u ^ m - v ^ m`, without primality assumptions on `p`.
* `TauCeti.pow_succ_dvd_pow_pow_sub_pow_pow`: if `c ∣ q` and `c ∣ a - b`, then
  `c ^ (k + 1) ∣ a ^ q ^ k - b ^ q ^ k`.
-/

public section

namespace TauCeti

/-- If a ring endomorphism `φ` satisfies `φ(q) = q ^ p`, its iterates satisfy
`φ^s(q) = q ^ (p ^ s)`. -/
theorem pow_apply_of_apply_eq_pow {R : Type*} [Semiring R] {φ : R →+* R} {q : R} {p : ℕ}
    (hq : φ q = q ^ p) (s : ℕ) : (φ ^ s) q = q ^ p ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [RingHom.coe_pow, Function.iterate_succ_apply', ← RingHom.coe_pow, ih, map_pow, hq,
      ← pow_mul, ← pow_succ']

variable {R : Type*} [CommRing R]

end TauCeti
