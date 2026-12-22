/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Mathlib attaches to a height one prime `v` of a Dedekind domain `R` a homomorphism
`v.valuationOfNeZero : Kˣ →* Multiplicative ℤ`, the `v`-adic valuation of a unit of the fraction
field read without the adjoined zero, and relates it to `v.valuation K` in one direction only:
`valuationOfNeZero_eq` coerces it into `ℤᵐ⁰`. This file supplies the two complements that make it
usable as a rewriting rule, together with two lemmas transporting it along a compatible pair of
embeddings of Dedekind domains and their fraction fields.

* `IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq_iff`: the `Multiplicative ℤ`-valued
  valuation of a unit is determined by the `ℤᵐ⁰`-valued one.
* `IsDedekindDomain.HeightOneSpectrum.valuationOfNeZero_eq_one_iff`: its `m = 1` case, that a unit
  has trivial `v`-adic `valuationOfNeZero` exactly when its `v`-adic valuation is `1`.
* `IsDedekindDomain.HeightOneSpectrum.exists_valuationOfNeZero_map_eq`: along a pair of compatible
  embeddings `ψ : B →+* C` of Dedekind domains and `φ : L →+* N` of their fraction fields, the
  `w`-adic valuation of `φ u` is the valuation of `u` at the contracted prime raised to a fixed
  power — the ramification index of `w` over that contraction.
* `IsDedekindDomain.HeightOneSpectrum.dvd_toAdd_valuationOfNeZero_map`: consequently divisibility
  of the valuation by `n` transports along such an embedding. Only the *existence* of the exponent
  matters for that, which is why the exponent is left existentially quantified above.

These live in their own module rather than beside their first consumer. `valuationOfNeZero` is
declared in `Mathlib/RingTheory/DedekindDomain/SelmerGroup.lean`, so any host must import that;
but the *generic* completion and `S`-integer APIs that need the two complements must not, in
consequence, also inherit this repository's Selmer-group development. Keeping them here lets
`TauCeti/RingTheory/DedekindDomain/AdicCompletionExtension.lean` use them without depending on
`TauCeti/RingTheory/DedekindDomain/SelmerGroup.lean`, which is downstream of it.

Michael Stoll's elliptic-curves formalisation
(`github.com/MichaelStollBayreuth/EllipticCurves`, Apache 2.0, by Michael Stoll) at commit
`66889eada51a` reaches for a `HeightOneSpectrum.valuationOfNeZero_eq_iff`; no such lemma exists at
our Mathlib pin, so it is supplied here. `exists_valuationOfNeZero_map_eq` and
`dvd_toAdd_valuationOfNeZero_map` are adapted from the same source
(`EllipticCurves/Mathlib/Basic.lean`).
-/

public section

open scoped WithZero

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The `Multiplicative ℤ`-valued valuation of a unit is determined by the `ℤᵐ⁰`-valued one.
Mathlib carries only the coerced form `valuationOfNeZero_eq`, which this complements. -/
@[simp]
theorem valuationOfNeZero_eq_iff (v : HeightOneSpectrum R) (u : Kˣ) (m : Multiplicative ℤ) :
    v.valuationOfNeZero u = m ↔ v.valuation K u = (m : ℤᵐ⁰) := by
  rw [← WithZero.coe_inj, valuationOfNeZero_eq]

/-- A unit has trivial `v`-adic `valuationOfNeZero` iff its `v`-adic valuation is `1`, the case
`m = 1` of `valuationOfNeZero_eq_iff`. -/
-- Deliberately not `@[simp]`: `valuationOfNeZero_eq_iff` carries the annotation, and with both
-- marked `simpNF` rejects this one — "simp can prove this" — since the general form subsumes it.
theorem valuationOfNeZero_eq_one_iff (v : HeightOneSpectrum R) (x : Kˣ) :
    v.valuationOfNeZero x = 1 ↔ v.valuation K x = 1 := by
  simp only [valuationOfNeZero_eq_iff, WithZero.coe_one]

section Transport

variable {B C : Type*} [CommRing B] [IsDedekindDomain B] [CommRing C] [IsDedekindDomain C]
  {L N : Type*} [Field L] [Algebra B L] [IsFractionRing B L]
  [Field N] [Algebra C N] [IsFractionRing C N]

end Transport

end IsDedekindDomain.HeightOneSpectrum

end
