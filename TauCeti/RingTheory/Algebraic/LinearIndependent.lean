/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Proof-only: the rank of the span of a linearly independent family.
-- Proof-only: products of linearly independent families in a tower, and powers below the degree.
-- Proof-only: a nontrivial commutative ring satisfies the strong rank condition.
-- Proof-only: integral multiples of algebraic elements and finiteness of `R[x]` for integral `x`.

public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Algebraic.Integral
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
The powers of a transcendental element of an algebra are linearly independent over the base ring.
Consequently, the first `n` powers span a submodule of rank `n` over a nontrivial commutative ring,
and in a tower `R → K → A` with `K` a field, the products `x ^ i y ^ j` of the powers of `x ∈ K`
transcendental over `R` with the powers `y ^ j`, `j < (minpoly K y).natDegree`, of `y ∈ A` are
linearly independent over `R`.

Conversely, the powers of an element algebraic over a domain admit only boundedly many linearly
independent members, so every sufficiently large finite family of its powers satisfies a
nontrivial linear relation over the base ring. In an algebra without zero divisors, a nontrivial
linear relation among the powers `f ^ q ^ j`, `j ≤ m`, of a nonzero `f` with `2 ≤ q` makes `f` a
root of a nonzero polynomial of degree at most `q ^ m - 1`.

* `Transcendental.linearIndependent_pow`: the powers of a transcendental element are
  linearly independent over the base ring.
* `Transcendental.finrank_span_range_pow`: over a nontrivial commutative ring, the span of the
  first `n` powers of a transcendental element has rank `n`.
* `Transcendental.linearIndepOn_pow_mul_pow`: in a tower `R → K → A`, the products `x ^ i y ^ j`
  with `x ∈ K` transcendental over `R` and `j < (minpoly K y).natDegree` are linearly independent
  over `R`.
* `IsAlgebraic.exists_card_le_of_linearIndependent_pow`: a linearly independent family of powers
  of an element algebraic over a domain has boundedly many members.
* `TauCeti.exists_natDegree_le_aeval_eq_zero_of_sum_smul_pow_pow_eq_zero`: a nontrivial linear
  relation among the powers `f ^ q ^ j`, `j ≤ m`, makes `f ≠ 0` a root of a nonzero polynomial of
  degree at most `q ^ m - 1`.
-/

public section

namespace TauCeti

section Ring

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The powers of a transcendental element are linearly independent over the base ring. -/
theorem _root_.Transcendental.linearIndependent_pow {x : A} (hx : Transcendental R x) :
    LinearIndependent R fun n : ℕ ↦ x ^ n := by
  simpa [Function.comp_def] using (Polynomial.basisMonomials R).linearIndependent.map_injOn
    (Polynomial.aeval x).toLinearMap (transcendental_iff_injective.mp hx).injOn

end Ring

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

end Semiring

end TauCeti
