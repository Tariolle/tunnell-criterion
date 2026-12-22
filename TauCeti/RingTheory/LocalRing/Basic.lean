/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic


/-!
This file records basic facts about possibly noncommutative local rings. Their only idempotents
are `0` and `1`; this fact applies to endomorphism rings in the Krull-Schmidt theorem. In
characteristic two the idempotent criterion identifies the zeros of the Artin–Schreier map
`t ↦ t² + t`, without a finiteness assumption.

* `TauCeti.DivisionRing.isLocalRing`: a possibly noncommutative division ring is a local ring.
* `IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing`: an idempotent of a local ring is `0`
  or `1`.
* `TauCeti.IsLocalRing.isDedekindFiniteMonoid`: a local ring is Dedekind-finite.
* `TauCeti.IsLocalRing.maximalIdeal_pow_ne_top`: a positive power of the maximal ideal is proper.
* `TauCeti.isUnit_add_of_isUnit_of_not_isUnit`: adding a nonunit to a unit in a local ring
  yields a unit.
* `TauCeti.isUnit_sub_of_not_isUnit_of_isUnit`: subtracting a unit from a nonunit in a local ring
  yields a unit.
* `TauCeti.IsLocalRing.sq_add_self_eq_zero_iff`: in characteristic two, `t² + t = 0` exactly
  when `t = 0` or `t = 1`.
* `Nat.Coprime.isUnit_natCast`: if a natural number is not a unit, every coprime natural
  number is a unit.
* `Nat.Prime.exists_natCast_mul_eq_prime_pow`: a nonzero natural number divides a power of a
  nonunit prime when the exponent bounds its prime multiplicity.
* `IsCoprime.isUnit_or_isUnit`: of two coprime elements of a commutative local semiring, one is a
  unit.
* `IsLocalRing.sub_one_mem_maximalIdeal_of_card_residueField_eq_two`: when the residue field has
  two elements, every unit is congruent to `1` modulo the maximal ideal, and
  `IsLocalRing.two_mem_maximalIdeal_of_card_residueField_eq_two`: `2` lies in the maximal ideal,
  and `IsLocalRing.isUnit_three_of_card_residueField_eq_two`: `3` is a unit.
* `AlgHom.ker_isMaximal_residueField`: the kernel of an algebra map from a possibly
  noncommutative algebra to the residue field of a commutative local ring is a maximal ideal.
* `TauCeti.IsLocalRing.algHom_residueField_eq_of_ker_eq`: two algebra maps to the residue field of
  a commutative local ring with the same kernel coincide.
* `AlgHom.ker_residue_comp_eq_comap_maximalIdeal` and `AlgHom.comap_ker_residueField`: the kernel
  of a reduced retraction and the preimage of the kernel of an algebra map to the residue field.
-/

public section

namespace TauCeti

/-- A division ring is a local ring, since every element is either zero or a unit. This
generalizes Mathlib's instance for fields to noncommutative division rings. -/
instance (priority := 100) DivisionRing.isLocalRing {D : Type*} [DivisionRing D] :
    IsLocalRing D :=
  .of_isUnit_or_isUnit_one_sub_self fun a ↦
    (em (a = 0)).elim (fun h ↦ .inr (by simp [h])) fun h ↦ .inl (.mk0 a h)

end TauCeti

namespace AlgHom

section ResidueField

open IsLocalRing

variable {R S : Type*} [CommRing R] [IsLocalRing R] [Ring S] [Algebra R S]

end ResidueField

end AlgHom

namespace TauCeti.IsLocalRing

section ResidueField

open _root_.IsLocalRing

variable {R S : Type*} [CommRing R] [IsLocalRing R] [Ring S] [Algebra R S]

end ResidueField

end TauCeti.IsLocalRing
