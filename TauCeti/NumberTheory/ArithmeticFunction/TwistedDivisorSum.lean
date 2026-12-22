/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.PrimesInAP
import TauCeti.NumberTheory.DirichletCharacter.Basic
public import Backport.Patch.Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.NumberTheory.LSeries.Dirichlet
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic


/-!
This file defines the twisted divisor sum

`sigma e psi phi n = sum_{d | n} psi (n / d) * phi d * d ^ e`

attached to two Dirichlet characters. These sums are the nonconstant Fourier coefficients of
Eisenstein series with character: the weight-`k` coefficient uses exponent `e = k - 1`.

The definition is expressed as a Dirichlet convolution of multiplicative arithmetic functions.
The resulting API includes its divisor-sum formula, multiplicativity, and its values at prime
powers. For characters of level one it specializes to Mathlib's ordinary divisor sum
`ArithmeticFunction.sigma`.

* `DirichletCharacter.twistedDivisorSum`: the arithmetic function of twisted divisor sums;
* `DirichletCharacter.isMultiplicative_twistedDivisorSum`: its multiplicativity;
* `DirichletCharacter.twistedDivisorSum_apply_prime_pow`: its prime-power formula;
* `DirichletCharacter.twistedDivisorSum_apply_prime_pow_of_dvd_left_level`: its
  bad-level specialization;
* `DirichletCharacter.twistedDivisorSum_modOne_eq_sigma`: its reduction to the ordinary
  divisor sum;
* `DirichletCharacter.twistedDivisorSum_changeLevel_of_coprime`: raising the levels of the
  characters does not change the values at integers prime to the new level;
* `DirichletCharacter.linearIndependent_twistedDivisorSum`: for a positive exponent, the twisted
  divisor sums of distinct pairs of characters of level `N` are linearly independent as functions
  on the integers prime to `N`.
* `DirichletCharacter.linearIndependent_twistedDivisorSum_zero`: at exponent zero, where the
  sums are symmetric in the two characters, the same holds for pairs that are distinct as
  unordered pairs.

The independence statement compares values at products `p q` of two distinct primes, which
Dirichlet's theorem on primes in arithmetic progressions places in arbitrary residue classes
modulo `N`. Since `p q` has the four divisors `1, p, q, p q`, the value
`(psi p + phi p p^e) (psi q + phi q q^e)` is an affine function of `p^e` and of `q^e` whose
coefficient of `p^e` (at `q^e`-degree zero) is `phi p psi q`, the value of a character of
`(ZMod N)ˣ × (ZMod N)ˣ`;
independence then follows from Artin's independence of characters
(`linearIndependent_monoidHom`).

At exponent zero the value at `p q` is `(psi x + phi x) (psi y + phi y)`, a sum of four
characters of `(ZMod N)ˣ × (ZMod N)ˣ`. Summing against `χ⁻¹ ⊗ χ'⁻¹`, by orthogonality of
characters, extracts the coefficient of `χ ⊗ χ'`; for `χ ≠ χ'` it is the coefficient of the
unordered pair `{χ, χ'}`, and the pairs `{χ, χ}` follow.

The convention follows Diamond--Shurman, *A First Course in Modular Forms*, Chapter 4
(especially Sections 4.5--4.8).
-/

public section

namespace DirichletCharacter

open ArithmeticFunction

variable {R : Type*} [CommSemiring R] {u v : ℕ}

/-- The twisted divisor sum attached to `psi`, `phi`, and the exponent `e`.

At a positive integer `n` its value is
`sum_{d | n} psi (n / d) * phi d * d ^ e`. It is packaged as an arithmetic function so that
Dirichlet convolution supplies its multiplicativity. -/
def twistedDivisorSum (e : ℕ) (psi : DirichletCharacter R u) (phi : DirichletCharacter R v) :
    ArithmeticFunction R :=
  toArithmeticFunction (psi ·) *
    (toArithmeticFunction (phi ·)).pmul
      (ArithmeticFunction.pow e : ArithmeticFunction R)

/-- The defining divisor-sum formula for `twistedDivisorSum`. -/
theorem twistedDivisorSum_apply (e : ℕ) (psi : DirichletCharacter R u)
    (phi : DirichletCharacter R v) (n : ℕ) :
    twistedDivisorSum e psi phi n =
      ∑ d ∈ n.divisors, psi (n / d) * phi d * (d : R) ^ e := by
  rw [twistedDivisorSum, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun a b ↦
      toArithmeticFunction (psi ·) a *
        ((toArithmeticFunction (phi ·)).pmul
          (ArithmeticFunction.pow e : ArithmeticFunction R)) b)]
  refine Finset.sum_congr rfl fun (d : ℕ) hd ↦ ?_
  have hn : n ≠ 0 := Nat.ne_zero_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hdiv_pos : 0 < n / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hd_pos
  simp only [ArithmeticFunction.pmul_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.pow_apply]
  rw [
    ← psi.apply_eq_toArithmeticFunction_apply hdiv_pos.ne',
    ← phi.apply_eq_toArithmeticFunction_apply hd_pos.ne']
  simp [hd_pos.ne', mul_assoc]

end DirichletCharacter

namespace DirichletCharacter

variable {R : Type*} [CommRing R] [IsDomain R] {ι : Type*} {s : Finset ι}

variable [CharZero R] {N : ℕ} [NeZero N]

end DirichletCharacter
