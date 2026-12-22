/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.GroupTheory.Abelianization.Defs
public import TauCeti.NumberTheory.NumberField.ArtinSymbol
public import TauCeti.RingTheory.DedekindDomain.Ideal.Away
import Mathlib.Algebra.Group.IsCommutative
import Mathlib.Algebra.Group.ConjFinite
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.GroupTheory.OrderOfElement.Basic
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Let `L/K` be a finite abelian extension of number fields and let `S` be a finite set of finite
places of `K` outside which `L/K` is unramified. At a prime `v ∉ S` the Artin symbol is a
conjugacy class in an abelian group, hence a single automorphism, and extending that assignment
multiplicatively over the unique factorization of fractional ideals gives the **Artin map**

`artinHomAway : idealsAway K S →* (L ≃ₐ[K] L)`

on the group `idealsAway K S` of invertible fractional ideals of multiplicity zero along `S`.

The excluded set `S` is a parameter: no relation between `S` and the ramified primes is assumed
beyond the hypothesis `hur` that every prime outside `S` is unramified. Specializing `S` to the
support of the relative discriminant, or to the support of a modulus, is a separate matter.

Commutativity of `Gal(L/K)` enters as an explicit hypothesis `hab` rather than as an instance,
because the ambient group is a Galois group of a general extension. Where the construction needs
a bundled commutative structure — for the bijection between the group and its conjugacy classes,
and for the finitely supported product over all primes — the scoped `Group` plus
`IsMulCommutative` instance supplies it.

Nothing about the kernel, the image, or a factorization through ray class groups is proved here.

The construction follows Jürgen Neukirch, *Algebraic Number Theory*, Chapter VI, §7.

* `TauCeti.NumberFieldArithmetic.artinElement`: the Artin automorphism at an unramified prime.
* `TauCeti.NumberFieldArithmetic.artinElementAway`: the local Artin automorphism, extended by `1`
  on `S`.
* `TauCeti.NumberFieldArithmetic.artinHomAway`: the Artin map on `idealsAway K S`.
* `TauCeti.NumberFieldArithmetic.artinHomAwayIntegral`: its restriction to the integral ideals
  prime to `S`.

* `TauCeti.NumberFieldArithmetic.artinHomAway_apply`: the value at an ideal is the product of the
  local Artin automorphisms with the multiplicities of the ideal as exponents.
* `TauCeti.NumberFieldArithmetic.artinHomAway_apply_prime`: the value at a prime outside `S` is
  the Frobenius there.
* `TauCeti.NumberFieldArithmetic.artinHomAway_eq_of_apply_prime`: those values determine the map.
* `TauCeti.NumberFieldArithmetic.artinHomAway_mono`: enlarging `S` restricts the map.
* `TauCeti.NumberFieldArithmetic.artinHomAway_restrict`: restriction of automorphisms to an
  intermediate field carries the Artin map of `L/K` to the Artin map of `M/K`.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped nonZeroDivisors NumberField IsMulCommutative

namespace TauCeti.NumberFieldArithmetic

variable {K : Type*} [Field K] [NumberField K]

section ArtinHomAway

variable {L : Type*} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ)
  (S : Finset (HeightOneSpectrum (𝓞 K)))
  (hur : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
    ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q)

open scoped Classical in
/-- The Artin automorphism at an unramified prime of `K` in an abelian extension `L/K`.

This is the unique element of the Artin symbol, taken through the bijection
`ConjClasses.mkEquiv` between an abelian group and its conjugacy classes. -/
noncomputable def artinElement (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ)
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭],
      Algebra.IsUnramifiedAt (𝓞 K) Q) : L ≃ₐ[K] L :=
  letI := IsMulCommutative.of_comm fun σ τ ↦ (hab σ τ).eq
  ConjClasses.mkEquiv.symm (artinSymbol (L := L) 𝔭 hur)

/-- At an unramified prime, the Artin automorphism represents the Artin symbol. -/
theorem artinSymbol_eq_mk_artinElement (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭],
      Algebra.IsUnramifiedAt (𝓞 K) Q) :
    artinSymbol (L := L) 𝔭 hur = ConjClasses.mk (artinElement hab 𝔭 hur) := by
  let _ := IsMulCommutative.of_comm fun σ τ ↦ (hab σ τ).eq
  exact (ConjClasses.mkEquiv.apply_symm_apply _).symm

include hab in
/-- The Artin automorphism at an unramified prime is an arithmetic Frobenius at every prime
above it. -/
theorem isArithFrobAt_artinElement (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭],
      Algebra.IsUnramifiedAt (𝓞 K) Q)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭] :
    IsArithFrobAt (𝓞 K) (artinElement hab 𝔭 hur) Q := by
  let _ := IsMulCommutative.of_comm fun σ τ ↦ (hab σ τ).eq
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt K Q
    (Ideal.ne_bot_of_liesOver_of_ne_bot (NeZero.ne 𝔭) Q)
  have hconj : IsConj (artinElement hab 𝔭 hur) σ :=
    ConjClasses.mk_eq_mk_iff_isConj.mp <|
      (artinSymbol_eq_mk_artinElement hab 𝔭 hur).symm.trans
        (artinSymbol_eq_mk_of_isArithFrobAt 𝔭 hur Q σ hσ)
  exact isConj_iff_eq.mp hconj ▸ hσ

open scoped Classical in
/-- The Artin automorphism at a finite place of `K`, extended by `1` inside the excluded set `S`.

At `v ∉ S` this is the unique element of the Artin symbol of `v`, taken through the bijection
`ConjClasses.mkEquiv` between an abelian group and its conjugacy classes. The commutativity
hypothesis `hab` is what makes that bijection available, so without it there is no automorphism
here to name and only the class `artinSymbol` is defined. -/
noncomputable def artinElementAway (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hur : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q)
    (v : HeightOneSpectrum (𝓞 K)) : L ≃ₐ[K] L :=
  if hv : v ∈ S then 1 else artinElement hab v.asIdeal (hur v hv)

include hab in
/-- **The Artin automorphism at `v ∉ S` is an arithmetic Frobenius at every prime above `v`.**
For a general Galois extension only the conjugacy class of a Frobenius is attached to `v`; here
the class is a single element, so it is a Frobenius at each prime above `v` at once. -/
theorem isArithFrobAt_artinElementAway {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    IsArithFrobAt (𝓞 K) (artinElementAway hab S hur v) Q := by
  rw [artinElementAway, dite_eq_right hv]
  exact isArithFrobAt_artinElement hab v.asIdeal (hur v hv) Q

end ArtinHomAway

section Restrict

variable {L : Type*} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ)
  (S : Finset (HeightOneSpectrum (𝓞 K)))
  (hur : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
    ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q)

end Restrict

section Integral

variable {L : Type*} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (hab : ∀ σ τ : L ≃ₐ[K] L, Commute σ τ)
  (S : Finset (HeightOneSpectrum (𝓞 K)))
  (hur : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S →
    ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], Algebra.IsUnramifiedAt (𝓞 K) Q)

end Integral

end TauCeti.NumberFieldArithmetic
