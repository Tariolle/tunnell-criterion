/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Jacobson.Ideal
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic


/-!
This file gathers the basic consequences of Henselianity that Mathlib does not provide.

Mathlib has both halves of the comparison between `HenselianRing R I`, which lifts a simple root
over `R ⧸ I`, and `HenselianLocalRing R`, which lifts a simple root over the residue field, except
for the step that produces the local class from the ideal-theoretic one at `I = 𝔪`. So
`IsAdicComplete.henselianRing` never reaches `HenselianLocalRing`, and the Henselian API is
unavailable for a complete local ring such as the integers of a complete discretely valued field.

The step is short: the two differ only in their simplicity hypothesis, `IsUnit (f' a₀)` against
`IsUnit (Ideal.Quotient.mk 𝔪 (f' a₀))`, and over a local ring a unit maps to a unit.

`HenselianRing R J` lifts simple roots of monic polynomials only, but the monicity is not needed.
If `f(a₀) ∈ J` and `f'(a₀)` is a unit, write `f(a₀ + X) = c + u X + ⋯` with `c ∈ J` and `u` a unit,
of degree `n`. The substitution `X = c / U` turns it into `U⁻ⁿ c m(U)` for the monic polynomial
`m(U) = Uⁿ + ∑ fᵢ₊₁ cⁱ Uⁿ⁻¹⁻ⁱ`, whose reduction `Uⁿ⁻¹ (U + u)` has the simple root `-u`. A lift `U`
of that root is a unit because `J` lies in the Jacobson radical, and `a₀ + c / U` is the root
of `f`, with `a₀ + c / U ≡ a₀ mod J`.

The second half of the file extracts roots. Let `R` be a ring that is Henselian at an ideal `J`,
and let `n` be a natural number that is invertible in `R`. Then every element `w` congruent to `1`
modulo an ideal `I ≤ J` has an `n`-th root that is itself congruent to `1` modulo `I`.

This is the standard source of `n`-th roots of principal units away from the residue
characteristic: over the integer ring of a local field it shows that each positive-depth step of
the unit filtration is carried onto itself by the `n`-th power map.

Without assuming `2` invertible, every element of `1 + 4J` is a square. This supplies deep
square roots in residue characteristic two, by solving `t² + t = c` for `c ∈ J`.

Finally, for a monic quadratic whose discriminant is a unit, any root modulo the Henselian ideal is
simple and lifts to a root in the ring; when it has such a root, all its roots in an algebra without
zero divisors, commutative or not, already lie in the ring.

* `TauCeti.HenselianRing.henselianLocalRing`: a local ring that is Henselian at its maximal ideal
  is a Henselian local ring.
* `TauCeti.IsAdicComplete.henselianLocalRing`: a local ring that is complete for the adic topology
  of its maximal ideal is a Henselian local ring.
* `TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq`: a simple power root in the
  residue field lifts to a root with the same residue.
* `Polynomial.exists_isRoot_sub_mem`: Hensel's lemma for a polynomial
  that need not be monic, over any Henselian pair.
* `Polynomial.existsUnique_isRoot_sub_mem`: the lifted root is unique in its residue class modulo
  `J`.
* `TauCeti.HenselianLocalRing.exists_conic_eq`: a smooth conic perturbed by a cubic in the
  maximal ideal lifts each solution of its residue equation to a solution over the ring.
* `TauCeti.HenselianRing.exists_pow_eq_and_sub_one_mem_of_sub_one_mem`: if `n` is invertible,
  `I ≤ J` and `w ≡ 1 mod I`, then `w = a ^ n` for some `a ≡ 1 mod I`.
* `TauCeti.HenselianRing.exists_le_pow_eq_one_add`: in a local ring Henselian at its maximal
  ideal, `1 + m` with `m ∈ 𝓂` is a `k`-th power for arbitrarily large `k : ℕ`.
* `TauCeti.HenselianRing.isSquare_one_add_four_mul_of_mem`: every element of `1 + 4J` is a square.
* `TauCeti.HenselianRing.exists_quadratic_root_of_isUnit_discrim`: a root modulo `I` of a monic
  quadratic `X ^ 2 + b X + c` with unit discriminant lifts to a root in `R` with unit derivative.
* `TauCeti.HenselianRing.mem_range_algebraMap_of_isUnit_discrim`: when such a quadratic has a root
  modulo `I`, all its roots in `R`-algebras without zero divisors already lie in `R`.
* `TauCeti.HenselianRing.mem_range_algebraMap_of_sq_add_mul_add_eq_zero_of_isUnit`: its case `b` a
  unit and `c ∈ I`, where the root modulo `I` is `0`.

Hensel's lemma applied to `X ^ n - w` at the approximate root `1` produces a root `a` with
`a ≡ 1` modulo `J` only. The congruence is then sharpened to `I` through the factorization
`a ^ n - 1 = (1 + a + ⋯ + a ^ (n - 1)) * (a - 1)`, whose first factor reduces to `n` modulo `J`
and is therefore a unit, `J` lying in the Jacobson radical.
-/

public section

open Polynomial

namespace TauCeti

open IsLocalRing

/-- A local ring that is Henselian at its maximal ideal is a Henselian local ring. The two
hypotheses differ only in their simplicity condition, which asks the derivative to be a unit in the
residue field rather than in the ring, and over a local ring the image of a unit is a unit.

This is not an instance: Mathlib already registers the converse implication as one, so the pair
would form an instance cycle. -/
theorem HenselianRing.henselianLocalRing (R : Type*) [CommRing R] [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] : HenselianLocalRing R where
  is_henselian f hf a₀ h₁ h₂ :=
    HenselianRing.is_henselian (I := maximalIdeal R) f hf a₀ h₁ (h₂.map _)

/-- A local ring that is complete for the adic topology of its maximal ideal is a Henselian local
ring. This is Mathlib's `IsAdicComplete.henselianRing` at `I = 𝔪`, read through
`TauCeti.HenselianRing.henselianLocalRing`. -/
instance IsAdicComplete.henselianLocalRing (R : Type*) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] : HenselianLocalRing R :=
  HenselianRing.henselianLocalRing R

namespace HenselianLocalRing

/-- If `n` is a unit, a unit residue root of `X ^ n - u` lifts to a root with the same residue. -/
theorem exists_pow_eq_of_residue_pow_eq {R : Type*} [CommRing R] [HenselianLocalRing R]
    {n : ℕ} (hn : IsUnit (n : R)) {x₀ u : R} (hx₀ : IsUnit x₀)
    (h : residue R x₀ ^ n = residue R u) :
    ∃ x : R, x ^ n = u ∧ residue R x = residue R x₀ := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have heval : (X ^ n - C u).eval x₀ ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp [map_sub, map_pow, h]
  have hder : IsUnit ((X ^ n - C u).derivative.eval x₀) := by
    have hd : (X ^ n - C u).derivative.eval x₀ = (n : R) * x₀ ^ (n - 1) := by
      simp [derivative_X_pow]
    exact hd ▸ hn.mul (hx₀.pow _)
  obtain ⟨x, hx, hres⟩ := HenselianLocalRing.is_henselian _
    (monic_X_pow_sub_C u hn0) x₀ heval hder
  refine ⟨x, by simpa [sub_eq_zero] using hx, ?_⟩
  exact (Ideal.Quotient.eq).mpr hres

end HenselianLocalRing

end TauCeti

namespace Polynomial

end Polynomial

namespace TauCeti.HenselianLocalRing

open IsLocalRing

end TauCeti.HenselianLocalRing

namespace TauCeti

namespace HenselianRing

variable {R : Type*} [CommRing R]

end HenselianRing

end TauCeti
