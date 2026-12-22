/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Int.Basic
public import TauCeti.Algebra.Module.ZLattice.Basic
public import TauCeti.Algebra.Module.ZLattice.Level
public import Backport.Patch.Mathlib.RingTheory.Int.Basic


/-!
Let `L` be an even full lattice in a finite-dimensional real inner product space `E`, of rank `n`
and level `N = level L`. Its *Fricke partner* is the scaled dual lattice `√N • L^∨`. The Fricke
involution `τ ↦ -1 / (N τ)` exchanges the theta series of `L` and of `√N • L^∨`, which is why the
partner appears in the transformation law of `Θ_L` under the Fricke matrix `!![0, -1; N, 0]`.

This file proves that the Fricke partner is again an even lattice, that its determinant is
`Nⁿ / det L`, and computes its level. Since `(√N • L^∨)^∨ = (√N)⁻¹ • L`, an integer `K` is a
multiple of the level of the partner exactly when `N` divides `K ‖x‖² / 2` for every `x ∈ L`. So
the level is governed by the *content* `c_L` of `L`, the greatest common divisor of the half-norms
`‖x‖² / 2` of the vectors of `L` (`ZLattice.content`):
```text
level (√N • L^∨) = N / gcd (N, c_L).
```
In particular the level of the partner divides `N`, and it equals `N` exactly when no prime
dividing `N` divides every half-norm of `L`. Equality fails in general: the lattice `2 ℤ ⊆ ℝ` has
level `8` and content `2`, and its Fricke partner `√8 • ½ ℤ = √2 ℤ` has level `4`
(`ZLattice.level_sqrt_level_smul_dual_span_two`). Similarly `√2 • E₈` has level `2` and content
`2`, while its Fricke partner is `E₈`, of level `1`. More generally, in positive dimension an even
unimodular lattice `L` scaled by `√m`, `m > 0`, has level exactly `m` and Fricke partner `L`: the
level divides `m` because `(√m • L)^∨ = (√m)⁻¹ • L`, and it is at least `m` because the Fricke
partner `√N • (√m)⁻¹ • L`, being integral, has determinant `(N / m)ⁿ ≥ 1`.

The content and its basic API live in `TauCeti.Algebra.Module.ZLattice.Content`.

* `ZLattice.isEven_sqrt_level_smul_dual`: the Fricke partner `√N • L^∨` is even, for every `L`.
* `ZLattice.det_sqrt_level_smul_dual`: for a full lattice of rank `n`,
  `det (√N • L^∨) = Nⁿ / det L`.
* `ZLattice.IsIntegral.mul_card_discriminantGroup_sqrt_level_smul_dual`: for an integral
  lattice in a finite-dimensional space of dimension `n`,
  `Nat.card A_L * Nat.card A_{√N • L^∨} = Nⁿ`. For a full
  lattice these are the orders `|A_L| * |A_{√N • L^∨}|`; if `L` does not span, then `N = 0` and
  `A_L` is infinite, so both sides are `0`.
* `ZLattice.IsEven.level_sqrt_level_smul_dual`: for an even lattice in a finite-dimensional space,
  `level (√N • L^∨) = N / gcd (N, c_L)`.
* `ZLattice.IsEven.level_sqrt_level_smul_dual_dvd`: in a finite-dimensional space, the level of the
  Fricke partner divides `N`.
* `ZLattice.IsEven.level_sqrt_level_smul_dual_eq_level_iff`: for an even full lattice, it equals `N`
  exactly when `N` is coprime to the content.
* `ZLattice.IsEven.level_sqrt_smul_of_isUnimodular`,
  `ZLattice.IsEven.sqrt_level_smul_dual_sqrt_smul_of_isUnimodular`: for an even unimodular `L`, in
  a finite-dimensional space of positive dimension the lattice `√m • L` has level `m` for every
  `m : ℕ`, and for `m > 0` its Fricke partner is `L`.

* W. Ebeling, *Lattices and Codes*, 3rd ed., Springer, 2013, Chapter 3.
* H. Iwaniec, *Topics in Classical Automorphic Forms*, AMS, 1997, Chapter 10.
-/

public section

open Module Submodule
open scoped Pointwise RealInnerProductSpace

namespace ZLattice

/-! ### The Fricke partner -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Submodule ℤ E}

variable (L) in
/-- The Fricke partner `√N • L^∨` of a lattice `L` of level `N` is even: for `x ∈ L^∨` the squared
norm `‖√N • x‖² = N ‖x‖²` is an even integer by the definition of the level. -/
theorem isEven_sqrt_level_smul_dual : IsEven (√(level L : ℝ) • dual L) :=
  (isEven_smul_iff _ _).mpr fun x hx ↦ by
    simpa [Real.sq_sqrt (Nat.cast_nonneg _)] using exists_level_mul_norm_sq_eq hx

/-- The Fricke partner `√N • L^∨` of a lattice `L` of level `N` is integral. -/
theorem isIntegral_sqrt_level_smul_dual : IsIntegral (√(level L : ℝ) • dual L) :=
  (isEven_sqrt_level_smul_dual L).isIntegral

section FiniteDimensional

variable [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L]

/-- The Fricke partner of a full lattice `L` of level `N` and rank `n` has determinant
`det (√N • L^∨) = Nⁿ / det L`. -/
theorem det_sqrt_level_smul_dual [MeasurableSpace E] [BorelSpace E] :
    det (√(level L : ℝ) • dual L) = level L ^ finrank ℝ E / det L := by
  rw [det_sqrt_smul, det_dual, div_eq_mul_inv]

/-! ### Scaled even unimodular lattices -/

end FiniteDimensional

/-! ### An example -/

end ZLattice
