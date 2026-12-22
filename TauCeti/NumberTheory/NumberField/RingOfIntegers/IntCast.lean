/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Norm
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic


/-!
For a number field `K`, the norm of a rational integer `m` is `m ^ [K : ℚ]`, so divisibility,
unit status, and coprimality between rational integers or natural numbers are the same in `𝓞 K`
as in `ℤ` or `ℕ`. In particular `𝓞 K / n 𝓞 K` has characteristic `n`.

* `NumberField.RingOfIntegers.intCast_dvd_intCast`: `(m : 𝓞 K) ∣ n ↔ m ∣ n` for `m n : ℤ`.
* `NumberField.RingOfIntegers.natCast_dvd_natCast`,
  `NumberField.RingOfIntegers.span_natCast_eq_span_natCast`: `(m : 𝓞 K) ∣ n ↔ m ∣ n` and
  `Ideal.span {(m : 𝓞 K)} = Ideal.span {(n : 𝓞 K)} ↔ m = n` for `m n : ℕ`.
* `NumberField.RingOfIntegers.isUnit_intCast`, `NumberField.RingOfIntegers.isUnit_natCast`,
  `NumberField.RingOfIntegers.isUnit_natCast_iff`: `IsUnit (m : 𝓞 K) ↔ IsUnit m` for `m : ℤ` or
  `m : ℕ` (and `↔ m = 1` for `m : ℕ`).
* `NumberField.RingOfIntegers.isCoprime_intCast`, `NumberField.RingOfIntegers.isCoprime_natCast`:
  coprimality between integers or natural numbers is the same in `𝓞 K` as in `ℤ` or `ℕ`.
* `NumberField.RingOfIntegers.charP_quotient_span_natCast`: `𝓞 K / n 𝓞 K` has characteristic `n`.

* J. S. Milne, *Algebraic Number Theory*, Chapter 2, p. 31.
-/

public section

namespace NumberField.RingOfIntegers

variable {K : Type*} [Field K] [NumberField K]

/-- Divisibility between rational integers is the same in `𝓞 K` as in `ℤ`. -/
@[simp, norm_cast]
theorem intCast_dvd_intCast {m n : ℤ} : (m : 𝓞 K) ∣ (n : 𝓞 K) ↔ m ∣ n := by
  refine ⟨fun h ↦ ?_, Int.cast_dvd_cast _ _⟩
  simpa only [Algebra.norm_algebraMap, Int.pow_dvd_pow_iff Module.finrank_pos.ne'] using
    map_dvd (Algebra.norm ℤ) (show algebraMap ℤ (𝓞 K) m ∣ algebraMap ℤ (𝓞 K) n by simpa using h)

/-- Divisibility between natural numbers is the same in `𝓞 K` as in `ℕ`. -/
@[simp, norm_cast]
theorem natCast_dvd_natCast {m n : ℕ} : (m : 𝓞 K) ∣ (n : 𝓞 K) ↔ m ∣ n := by
  simpa using (intCast_dvd_intCast (K := K) (m := m) (n := n)).trans Int.natCast_dvd_natCast

variable (K) in
/-- The residue ring `𝓞 K / n 𝓞 K` has characteristic `n`. -/
instance charP_quotient_span_natCast (n : ℕ) : CharP (𝓞 K ⧸ Ideal.span {(n : 𝓞 K)}) n :=
  ⟨fun m ↦ by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton, natCast_dvd_natCast]⟩

end NumberField.RingOfIntegers
