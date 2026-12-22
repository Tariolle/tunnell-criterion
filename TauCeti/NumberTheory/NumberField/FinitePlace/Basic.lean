/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Analysis.AbsoluteValue.Equivalence
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.Algebra.Order.Hom.Lattice
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import TauCeti.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.RootsOfUnity.Basic
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.Normed.Field.WithAbs
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.RingTheory.DedekindDomain.Factorization
public import Backport.Patch.Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
This file records general facts about the finite places of a number field.

The nonzero values of a finite place are exactly the integer powers of its prime norm
(`apply_eq_absNorm_zpow`, `exists_ne_zero_apply_eq_absNorm_zpow`), using Mathlib's
`HeightOneSpectrum.valuation_surjective` for attainment.

The valuation dictionary `FinitePlace.mk_apply_le_one_iff` and
`FinitePlace.mk_apply_eq_one_iff` compares the finite-place absolute value with the adic valuation.
These comparisons follow Ralf Stephan's `ArithmeticHeights/SUnit.lean` in
`rwst/Subspace-Theorems` at `e443c2479e19f7665b31d8e94e2317c8ced1ca06` (Apache 2.0).
`FinitePlace.mk_apply_le_one_iff_algebraMap_mem` reads integrality in the adic completion instead,
and `FinitePlace.exists_apply_eq_one_forall_mul_mem_range` clears denominators of a finite
`v`-integral tuple by a single algebraic integer of `v`-adic absolute value `1`.

The file also records that a number field has infinitely many finite places: contraction
`HeightOneSpectrum (𝓞 K) → HeightOneSpectrum ℤ` is surjective and `HeightOneSpectrum ℤ` corresponds
to the rational primes. Recording `Infinite` instances for `HeightOneSpectrum (𝓞 K)` (for any
characteristic-zero field `K`) and `FinitePlace K`—and hence `Nonempty`—lets local-global arguments
pick a finite place with `Classical.arbitrary` (or `Finset.exists_notMem` outside a finite
exceptional set) whenever an invariant that is the same at every place must be read off at one
place.

When `K` contains a primitive `n`-th root of unity, the algebra map to the completion induces
`IsDedekindDomain.HeightOneSpectrum.adicCompletionRootsOfUnityEquiv`, identifying the `n`-th
roots of unity of `K` with those of the completion.

Two finite places are equal exactly when their absolute values are equivalent,
`NumberField.FinitePlace.eq_iff_isEquiv`, as Mathlib has for infinite places. For a prime `w` of a
finite extension over a prime `v`, Mathlib's
`equivHeightOneSpectrum_symm_apply_algebraMap` shows that on the base, the finite place of `w` is
the `e * f`-th power of that of `v`.

`NumberField.HeightOneSpectrum.log_adicAbv` reads the logarithm of the `v`-adic absolute value
as minus the `v`-adic order times `log N(v)`, the form in which valuations enter height estimates.

`NumberField.FinitePlace.finprod_comp_mk` reindexes a product over the finite places by the
height one primes of the ring of integers, and `NumberField.FinitePlace.mk_injective` records that
distinct primes give distinct places, so that a finite product over primes is one over places.

Finally, `NumberField.FinitePlace.hasFiniteMulSupport_iSup` records that the maximum of the
finite-place absolute values of the coordinates of a nonzero finite tuple is `1` at all but
finitely many finite places, and `NumberField.FinitePlace.hasFiniteMulSupport_max_one` and
`NumberField.FinitePlace.hasFiniteMulSupport_min_one` record the same for the absolute value of an
element truncated from below or above at `1`.

An algebraic integer is at most `1` at every finite place, `NumberField.FinitePlace.apply_le_one`,
and `NumberField.FinitePlace.exists_ne_zero_forall_apply_le` produces a nonzero algebraic integer
which is as small as prescribed at finitely many finite places. Its form
`NumberField.FinitePlace.exists_ne_zero_forall_mul_apply_le` clears prescribed bounds `R v` at
those places: `v d * R v ≤ 1`. When a finite place `u` lies outside that finite set,
`NumberField.FinitePlace.exists_apply_eq_one_forall_apply_le` and
`NumberField.FinitePlace.exists_apply_eq_one_forall_mul_apply_le` choose `d` to have `u d = 1` as
well. These follow Ralf Stephan's `DiophantineApproximation/FinitePlaceValues.lean` in
`rwst/Subspace-Theorems`, snapshot `c26d909dc48cf7fe` (Apache 2.0). Globally,
`NumberField.FinitePlace.exists_ne_zero_smul_apply_le_one` scales any finite tuple over `K` by a
nonzero scalar so that its coordinates are at most `1` at every finite place simultaneously.
-/

public section
noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti

variable {K : Type*} [Field K]

/-- The ring of integers of a field of characteristic zero has infinitely many height-one primes:
every rational prime lies under one. -/
instance [CharZero K] : Infinite (HeightOneSpectrum (𝓞 K)) :=
  Infinite.of_surjective (HeightOneSpectrum.under ℤ) (HeightOneSpectrum.under_surjective ℤ (𝓞 K))

end TauCeti

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
  (v : HeightOneSpectrum (𝓞 K))

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField.FinitePlace

variable {K : Type*} [Field K] [NumberField K]

end NumberField.FinitePlace

namespace NumberField.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K]

end NumberField.HeightOneSpectrum
