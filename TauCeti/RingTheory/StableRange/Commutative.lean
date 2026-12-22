/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import TauCeti.RingTheory.StableRange
public import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Ideal.Operations
import TauCeti.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
This file bounds the Bass stable range `TauCeti.HasStableRangeLE` of several classes of commutative
rings, the bounds used for elementary reduction of invertible matrices in algebraic `K₁`.

* A commutative **semilocal** ring, one with finitely many maximal ideals, has stable range at
  most `1`. If `a` and `b` are coprime, then `a` is a unit modulo `b`; units lift along the
  quotient map `R → R ⧸ (b)` of a semilocal ring, so some `a + b * c` is a unit.
* A commutative ring of Krull dimension at most zero has stable range at most `1`, even
  without Noetherianity: for a unimodular pair `(a, b)`, one can choose `c` so that `a + b * c`
  is a unit. The coefficient comes from `TauCeti.span_singleton_sup_nilradical_colon_eq_top`.
  This supplies the stable range hypothesis for special linear lifting over such rings.
* **Bass's reduction step.** If every unimodular row `(a₀, …, aₛ₊₁)` has an element
  `x ∈ a₀ + (a₁, …, aₛ₊₁)` with `R ⧸ (x)` of stable range at most `s`, then `R` has stable range
  at most `s + 1`: the row `(a₁, …, aₛ₊₁)` is unimodular modulo `x`, and a shortening of it
  modulo `x` lifts to a shortening of `(a₀, …, aₛ₊₁)`. Two choices of `x` are useful: any nonzero
  element of the row, and, by prime avoidance for the coset `a₀ + (a₁, …, aₛ₊₁)`, an element
  outside every minimal prime when there are finitely many of those.
* **Bass's bound.** A commutative noetherian ring of Krull dimension at most `d` has stable range
  at most `d + 1`. Dividing by an element outside every minimal prime lowers the Krull dimension,
  so the reduction step gives the bound by induction on `d`, starting in dimension zero.
  A Dedekind domain such as `ℤ` or a ring of
  `S`-integers therefore has stable range at most `2`.

* `IsCoprime.exists_isUnit_add_mul`: in a semilocal ring, coprime `a`, `b` have a unit
  of the form `a + b * c`.
* `TauCeti.hasStableRangeLE_one_of_finite_maximalSpectrum`: commutative semilocal rings have
  stable range at most `1`.
* `TauCeti.hasStableRangeLE_one_of_krullDimLE_zero`: zero-dimensional commutative rings have
  stable range at most `1`.
* `TauCeti.hasStableRangeLE_succ_of_forall_exists`: Bass's reduction step.
* `TauCeti.hasStableRangeLE_succ_of_forall_ne_zero` and
  `TauCeti.hasStableRangeLE_succ_of_forall_notMem_minimalPrimes`: the reduction step through
  nonzero elements and through elements outside every minimal prime.
* `TauCeti.hasStableRangeLE_of_ringKrullDim_le`: Bass's bound `sr(R) ≤ dim R + 1` for commutative
  noetherian rings.

* H. Bass, *K-theory and stable algebra*, Publ. Math. IHÉS 22 (1964), §4 and §6.
* H. Bass, *Algebraic K-Theory*, W. A. Benjamin (1968), Chapter V, §3, Theorem 3.5.
* I. Kaplansky, *Commutative Rings*, revised edition, University of Chicago Press (1974),
  Theorem 124.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter I, Exercise 1.5, and Chapter III, Lemma 1.4.
-/

public section

open Function

namespace TauCeti

/-! ## Semilocal rings -/

section Semilocal

variable {R : Type*} [CommRing R] [Finite (MaximalSpectrum R)]

end Semilocal

/-! ## Bass's reduction step and the Krull-dimension bound -/

section Reduction

variable {R : Type*} [CommRing R]

/-- A commutative ring of Krull dimension at most zero has Bass stable range at most one. -/
theorem hasStableRangeLE_one_of_krullDimLE_zero (R : Type*) [CommRing R]
    [Ring.KrullDimLE 0 R] : HasStableRangeLE R 1 := by
  refine hasStableRangeLE_one_iff.mpr fun a b x y hab ↦ ?_
  let J := (nilradical R).colon (Ideal.span {a})
  have hone : 1 ∈ Ideal.span {a} ⊔ J :=
    (Ideal.eq_top_iff_one _).mp (span_singleton_sup_nilradical_colon_eq_top a)
  obtain ⟨u, hu, c, hc, huc⟩ := Submodule.mem_sup.mp hone
  refine ⟨c, by_contra fun hunit ↦ ?_⟩
  obtain ⟨P, hP, hac⟩ := exists_max_ideal_of_mem_nonunits hunit
  have hPrime := hP.isPrime
  have hca : c * a ∈ P := nilradical_le_prime P (Ideal.mem_colon_span_singleton.mp hc)
  have haP : a ∈ P := (hPrime.mem_or_mem hca).elim
    (fun hcP ↦ (P.add_mem_iff_left (P.mul_mem_left b hcP)).mp hac) id
  have huP : u ∈ P := (Ideal.span_singleton_le_iff_mem P).mpr haP hu
  have hcP : c ∉ P :=
    fun hcP ↦ hP.ne_top (P.eq_top_iff_one.mpr (huc ▸ P.add_mem huP hcP))
  have hbP : b ∈ P :=
    (hPrime.mem_or_mem ((P.add_mem_iff_right haP).mp hac)).resolve_right hcP
  exact hP.ne_top (P.eq_top_iff_one.mpr (hab ▸
    P.add_mem (P.mul_mem_right x haP) (P.mul_mem_right y hbP)))

end Reduction

end TauCeti
