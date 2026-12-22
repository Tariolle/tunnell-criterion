/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.RingTheory.Jacobson.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
An integral ring homomorphism `g : S →+* T` lifts each prime ideal of `S` containing its kernel
to a prime ideal of `T`. This is Mathlib's `Ideal.exists_ideal_over_prime_of_isIntegral` stated
directly for `g`, so callers need not install an algebra structure.

Along an integral algebra, maximal ideals contract to maximal ideals, so the extension of an
ideal contained in the Jacobson radical of the contraction of an ideal `J` is contained in the
Jacobson radical of `J`.

For an integral algebra `S` over a local ring `R`, every maximal ideal of `S` therefore lies over
the maximal ideal of `R`. For local `S` this includes `maximalIdeal S`, for which Mathlib's
instance needs `IsLocalHom (algebraMap R S)`; an example is the integral closure of a local ring in
a field whenever that closure is local.

Incomparability over the zero ideal: an ideal of a `P`-algebra `B` lying over the zero ideal of `P`
is minimal as soon as it contains a minimal prime `p` with `B ⧸ p` algebraic over `P`.
Separately, along an integral algebra a prime lying over a prime minimal over an ideal `I` is
minimal over the extension of `I`.

* `Ideal.exists_comap_eq_of_isIntegral`: a prime of `S` containing the kernel of `g` is the
  contraction along `g` of a prime of `T`.
* `Ideal.primesOver_eq_singleton_under_of_primesOver_eq_singleton`: a prime alone above `p` in
  `T` contracts to a prime alone above `p` in any intermediate ring over which `T` is integral.
* `Ideal.comap_eq_maximalIdeal_of_isIntegral`: along an integral algebra over a local ring, every
  maximal ideal contracts to the maximal ideal.
* `Ideal.liesOver_maximalIdeal_of_isIntegral`: for an integral algebra `S` over a local ring `R`,
  every maximal ideal of `S` lies over `maximalIdeal R`.
* `TauCeti.radical_map_maximalIdeal_of_isIntegral`: along an integral algebra of local
  rings, the radical of the extended maximal ideal is the maximal ideal of the target.
* `Ideal.map_le_jacobson_of_isIntegral`: along an integral algebra, the extension of an ideal in
  the Jacobson radical of an ideal `K` lies in the Jacobson radical of any ideal `J` above `K`.
* `Ideal.map_le_ringJacobson_of_isIntegral`: along an integral algebra, not necessarily
  commutative, the extension of an ideal in the Jacobson radical of the source lies in the Jacobson
  radical of the target.
* `Ideal.mem_minimalPrimes_of_under_eq_bot_of_isAlgebraic_quotient`: an ideal over the zero ideal
  is minimal when it contains a minimal prime with algebraic quotient.
* `Ideal.mem_minimalPrimes_map_of_liesOver`: along an integral algebra, a prime over a prime
  minimal over `I` is minimal over `I S`.

* Ported from T. Dupuy, T. Tucker and Z. Wang,
  [pcfawd-formalization](https://github.com/tdupu/pcfawd-formalization) at commit
  `a39c3781b9850b9f3d5cbc9920322a3b8e365ef2` (Apache-2.0),
  `lean/Pcf/Stacks/Purity/FiniteAlgebraIdempotents.lean`: `map_le_jacobson_of_isIntegral`
  generalises the algebra form of its `Pcf.Stacks.map_le_jacobson_bot_of_le_jacobson_of_isIntegral`
  from the zero ideals to arbitrary ideals.
-/

public section

namespace Ideal

variable {S T : Type*} [CommRing S] [CommRing T]

end Ideal
