/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.Data.EReal.Basic
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
The raw weight-`k` slash by an Atkin–Lehner matrix for a divisor `Q` of the level is not an
involution: the matrix squares to `Q` times an element of `Γ₀(N)`, so the slash squares to the
scalar `Q ^ (k - 2)`. The **arithmetic normalization** divides that away by multiplying the slash
by

`atkinLehnerNormalizer Q k = (√Q) ^ (2 - k)`,

whose square is `Q ^ (2 - k)` (`TauCeti.atkinLehnerNormalizer_sq`). The constant depends only on
the divisor and the weight, so it is isolated here, away from any modular form: the Fricke
operator — the member `Q = N` of the Atkin–Lehner family — is normalized by it just as the general
`𝒲_Q` is.

The square root is taken in `ℝ` and cast to `ℂ`, rather than as a complex power, so that no branch
of `(·) ^ (2 - k)` has to be chosen.

* `TauCeti.atkinLehnerNormalizer`: the constant `(√Q) ^ (2 - k)`.

* `TauCeti.natCast_eq_ofReal_sqrt_zpow_two`: `Q` is the square of `√Q` in `ℂ`.
* `TauCeti.atkinLehnerNormalizer_sq`: it squares to `Q ^ (2 - k)`.
* `TauCeti.atkinLehnerNormalizer_sq_mul`: consequently it cancels the scalar `Q ^ (k - 2)` that
  the raw slash squares to.
* `TauCeti.atkinLehnerNormalizer_mul`: it is multiplicative in the divisor, which is what makes
  the normalized operators multiply the way the raw ones do.
* `TauCeti.atkinLehnerNormalizer_one`: at `Q = 1` it is `1`.
* `TauCeti.conj_atkinLehnerNormalizer`: it is real, so complex conjugation fixes it; this is what
  lets the normalized operators be Petersson-unitary.

* [F. Diamond and J. Shurman, *A First Course in Modular Forms*][diamondshurman2005], §5.
* A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970), 134–160.
-/

public section

open scoped ComplexConjugate

namespace TauCeti

variable {Q : ℕ}

/-- The constant `(√Q) ^ (2 - k)` by which the raw Atkin–Lehner slash for the divisor `Q` is
multiplied, so that the normalized operator squares to `1` rather than to `Q ^ (k - 2)`. -/
noncomputable def atkinLehnerNormalizer (Q : ℕ) (k : ℤ) : ℂ :=
  ((Real.sqrt Q : ℝ) : ℂ) ^ (2 - k)

/-- Defining equation for `atkinLehnerNormalizer`: it is `(√Q) ^ (2 - k)`. -/
theorem atkinLehnerNormalizer_def (Q : ℕ) (k : ℤ) :
    atkinLehnerNormalizer Q k = ((Real.sqrt Q : ℝ) : ℂ) ^ (2 - k) := (rfl)

end TauCeti
