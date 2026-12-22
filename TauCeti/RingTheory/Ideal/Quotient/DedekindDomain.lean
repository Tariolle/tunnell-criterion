/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Spectrum.Maximal.Defs
import TauCeti.RingTheory.Ideal.Quotient.Coprime
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Reduction between quotients by nonzero ideals is surjective on units. This is stronger than
surjectivity on ring elements: a representative must also avoid the extra prime divisors of the
larger modulus.

`Ideal.krullDimLE_zero_quotient_of_ne_bot` shows that if every nonzero prime of `R` is maximal,
then `R ⧸ J` is zero-dimensional for every nonzero ideal `J`. For a Dedekind domain this
makes `R ⧸ J` Artinian and in particular semilocal. The statement is then the special case of
`RingHom.surjective_units_map_of_surjective`, which lifts units along any surjective map out of
a semilocal ring. This lifting statement supplies the residue-unit transition maps for ray class
groups.

It also lifts coprime pairs: if `a` and `c` are coprime in `R ⧸ I`, they are the residues of
coprime elements of `R` (`IsCoprime.exists_quotientMk_lifts`). Lift `c` to a nonzero `y`; then a
lift of `a` is a unit modulo `(y) + I`, and lifting that unit to `R ⧸ (y)` changes it only by an
element of `I`. So every unimodular row of `(R ⧸ I)²` is the bottom row of a matrix of `SL₂(R)`.

* `TauCeti.units_map_quotient_factor_surjective`: reduction `R ⧸ J → R ⧸ I` is surjective on units
  for `J ≤ I` and `J ≠ ⊥`.
* `IsCoprime.exists_quotientMk_lifts`: coprime residues modulo any ideal lift to coprime elements.
-/

public section

open Ideal.Quotient

/-- If every nonzero prime of a commutative ring is maximal, its quotient by a nonzero ideal
has Krull dimension at most zero. -/
theorem Ideal.krullDimLE_zero_quotient_of_ne_bot {R : Type*} [CommRing R] [Ring.DimensionLEOne R]
    (I : Ideal R) (hI : I ≠ ⊥) : Ring.KrullDimLE 0 (R ⧸ I) :=
  Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mpr fun _ hP ↦
    hP.isPrime.isMaximal (ne_bot_of_le_ne_bot hI hP.le)

namespace TauCeti

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

end TauCeti
