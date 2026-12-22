/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import TauCeti.RingTheory.Frobenius
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.Frobenius
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
public import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.RingTheory.Ideal.LiesOver
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.Normed.Field.WithAbs
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Backport.Patch.Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Backport.Patch.Mathlib.RingTheory.DedekindDomain.Different
public import Backport.Patch.Mathlib.RingTheory.DedekindDomain.Factorization
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
For an extension `L/K` of number fields and a prime `Q` of `𝓞 L`, an arithmetic Frobenius
at `Q` is an automorphism `σ : L ≃ₐ[K] L` satisfying
`σ x ≡ x ^ #(𝓞 K ⧸ Q ∩ 𝓞 K) (mod Q)` for every `x : 𝓞 L`. The exponent is the
cardinality of the *base* residue ring, not the absolute norm of `Q`.

This file specializes Mathlib's Frobenius API to number fields:

* Frobenius elements exist at every nonzero prime in a Galois extension. The rational-prime
  form uses the base ring `ℤ`, with exponent `p`, whereas the relative form at `K = ℚ` uses
  the carrier `𝓞 ℚ`.
* At an unramified prime, two Frobenius automorphisms coincide. This conditional uniqueness
  requires no Galois hypothesis on the extension.
* An isomorphism of extensions transports the Frobenius condition to the matching ideal.

The square-root formulas work in any characteristic-zero field. At an ideal above an odd
prime `p`, a Frobenius sends a square root of an integer `d` with `p ∤ d` to
`legendreSym p d` times that root. At an ideal above `2`, for `d ≡ 1 (mod 4)`, it fixes the
root exactly when `d ≡ 1 (mod 8)` and negates it otherwise. These formulas describe Frobenius
on every generator of a multiquadratic field.

* `NumberField.exists_isArithFrobAt`: a relative Frobenius exists at every nonzero prime in
  a Galois extension of number fields.
* `NumberField.exists_isArithFrobAt_int_of_liesOver`: a `ℤ`-carrier Frobenius exists at
  every prime above a rational prime.
* `AlgEquiv.isArithFrobAt_autCongr`: an isomorphism of extensions transports Frobenius.
* `NumberField.isArithFrobAt_eq_of_isUnramifiedAt` and
  `NumberField.subsingleton_isArithFrobAt`: uniqueness at an unramified prime.
* `NumberField.isArithFrobAt_apply_sqrt` and
  `NumberField.isArithFrobAt_apply_sqrt_eq_self_iff`: the odd-prime square-root action and
  its fixing criterion.
* `TauCeti.isArithFrobAt_apply_sqrt_eq_self_iff_mod_eight` and
  `TauCeti.isArithFrobAt_apply_sqrt_two`: the square-root action at `2`.
-/

public section

open Ideal

open scoped NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

variable (K) in
omit [NumberField K] in
/-- **Relative Frobenius elements exist.** For a finite Galois extension `L/K` of number fields
and a nonzero prime `Q` of `𝓞 L`, some `σ ∈ Gal(L/K)` is an arithmetic Frobenius at `Q`. -/
theorem exists_isArithFrobAt {L : Type*} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    ∃ σ : L ≃ₐ[K] L, IsArithFrobAt (𝓞 K) σ Q := by
  have : CharZero K := (algebraMap K L).charZero
  have : FiniteDimensional ℚ K :=
    Module.Finite.of_injective (algebraMap K L).toRatAlgHom.toLinearMap
      (algebraMap K L).injective
  have : NumberField K := ⟨⟩
  let _ : Finite (𝓞 L ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ
  exact IsArithFrobAt.exists_of_isInvariant (𝓞 K) (L ≃ₐ[K] L) Q

end NumberField

namespace AlgEquiv

variable {K L L' : Type*} [Field K] [Field L] [Algebra K L] [Field L'] [Algebra K L']

end AlgEquiv

namespace NumberField

/-! ### Uniqueness at unramified primes -/

variable {K : Type*} [Field K] [CharZero K] {p : ℕ} [Fact p.Prime]

end NumberField

/-! ### Frobenius on square roots at 2

For `d ≡ 1 (mod 4)`, an arithmetic Frobenius at a prime above `2` fixes a square root of
`d` exactly when `d ≡ 1 (mod 8)`, and negates it when `d ≡ 5 (mod 8)`. The ambient field
need not be quadratic, so the result applies to each generator of a multiquadratic field.

The two roots have identical reductions in characteristic two. Instead one uses the algebraic
integer `(1 + √d) / 2`, whose conjugate is `1 - (1 + √d) / 2`; their difference has odd square
and hence is nonzero modulo the prime. This is the dyadic counterpart of the Legendre-symbol
formula for Frobenius at odd primes, and supplies its missing local input at an odd discriminant.

The classical quadratic splitting criterion is described in D. A. Cox,
*Primes of the Form x² + ny²*, §5.A.
-/

open NumberField

namespace TauCeti

end TauCeti
