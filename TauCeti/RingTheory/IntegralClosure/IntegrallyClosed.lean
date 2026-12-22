/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- The statements only need the public imports above.

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Regular
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
For a field `k` and a nontrivial commutative `k`-algebra `A`, being integrally closed in `A`
means every element of `A` algebraic over `k` is a constant. An algebraically closed field is
integrally closed in every domain algebra.

If `R` is integrally closed in `A`, divisibility in `R` can be tested on `n`-th powers by any
element of `R` that becomes a unit in `A`: a quotient `b / a` in `A` whose `n`-th power lies in `R`
is integral over `R`. This is the non-domain form of Mathlib's `IsIntegrallyClosed.pow_dvd_pow_iff`.

If `x ∈ R` is a nonzerodivisor and `R ⧸ (x)` is reduced, then `R` is integrally closed in its
localization `R[1/x]`: if `a / x` is integral over `R` then `a ^ n` is divisible by `x`, so `a` is,
and one removes the powers of `x` from a denominator one at a time. For instance, this applies to
the root `y` of `A[y] ⧸ (y ^ e - f)` for `e ≥ 1`, a nonzerodivisor `f` and a reduced `A ⧸ (f)`:
the quotient by `y` is `A ⧸ (f)`.

If a subring `S` of `B` is integrally closed in `B`, then its preimage under a ring homomorphism
`f : A → B` is integrally closed in `A`: an element of `A` integral over the preimage is sent by
`f` to an element integral over `S`, which therefore lies in `S`. Conversely, a surjective ring
homomorphism carries an integrally closed subring containing its kernel to an integrally closed
subring: lift a monic integral equation, whose evaluation then lies in the kernel.

An element of an integrally closed domain is a square in its fraction field exactly when it is a
square in the ring: a square root in the fraction field is integral, so it lies in the ring.

In an integrally closed domain, if `b ^ e = u ϖ ^ e` with `ϖ ≠ 0` and `e ≠ 0`, then `ϖ` divides
`b` (Mathlib's `IsIntegrallyClosed.pow_dvd_pow_iff`) and the quotient `b / ϖ` is an `e`-th root
of `u`.

* `TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic`: the elementwise criterion for a field
  to be integrally closed in a nontrivial commutative algebra.
* `IsIntegrallyClosedIn.transcendental_of_notMem_span_one`: if a field is integrally closed in a
  nontrivial algebra, every element outside the line spanned by `1` is transcendental.
* `TauCeti.isIntegrallyClosedIn_of_isAlgClosed`: an algebraically closed field is integrally
  closed in every domain algebra.
* `IsIntegrallyClosedIn.pow_dvd_pow_iff`: for `a ∈ R` invertible in `A` and `n ≠ 0`,
  `a ^ n ∣ b ^ n ↔ a ∣ b` in `R`.
* `IsIntegrallyClosedIn.exists_algebraMap_eq_of_pow_eq_algebraMap`: an element of `A` some nonzero
  power of which is the image of a unit of `R` is itself the image of a unit of `R`.
* `IsIntegrallyClosedIn.of_ringEquiv`: transport along a semilinear ring isomorphism.
* `IsIntegrallyClosedIn.of_isLocalization_of_le_powers`: `R` is integrally closed in its
  localization at any submonoid of the powers of a nonzerodivisor `x` with `R ⧸ (x)` reduced.
* `IsIntegrallyClosedIn.of_isLocalization_away`: the case of the localization `R[1/x]`.
* `IsIntegrallyClosedIn.of_isLocalization_away_of_radical_eq_span`: the same conclusion if
  the radical of `(x)` has a nonzerodivisor generator.
* `Subring.isIntegrallyClosedIn_comap`: the preimage of an integrally closed subring is integrally
  closed.
* `Subring.isIntegrallyClosedIn_map_of_ker_le`: a surjective ring homomorphism carries an
  integrally closed subring containing its kernel to an integrally closed subring.
* `Subring.mem_of_pow_mem_of_isIntegrallyClosedIn`: a subring integrally closed in `A` contains
  every element some positive power of which it contains.
* `IsIntegrallyClosed.dvd_of_eval_scaleRoots_eq_zero`: in an integrally closed domain, if `a / b`
  is a root of a monic polynomial `p`, in the form `(p.scaleRoots b)(a) = 0`, then `b ∣ a`.
* `TauCeti.exists_eq_mul_of_pow_eq_mul_pow`: in an integrally closed domain, an `e`-th root `b`
  of `u ϖ ^ e` gives an `e`-th root `b / ϖ` of `u`.
* `IsIntegrallyClosed.isSquare_algebraMap_iff`: an element of an integrally closed domain is a
  square in its fraction field if and only if it is a square in the ring.
* `Subring.perfectRing_of_isIntegrallyClosedIn`: a subring integrally closed in a perfect ring is
  perfect.
* `Function.LeftInverse.isIntegrallyClosed_of_nonZeroDivisors_le` and
  `Function.LeftInverse.isIntegrallyClosed`: a ring retract of an integrally closed commutative ring
  whose section preserves nonzerodivisors (in particular when the ambient ring has no zero divisors)
  is integrally closed.
-/

public section

namespace TauCeti

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- A field `k` is integrally closed in a nontrivial commutative `k`-algebra `A` exactly when
every element of `A` algebraic over `k` lies in the image of `k`. -/
theorem isIntegrallyClosedIn_iff_forall_isAlgebraic [Nontrivial A] :
    IsIntegrallyClosedIn k A ↔ ∀ x : A, IsAlgebraic k x → ∃ c : k, algebraMap k A c = x := by
  constructor
  · intro h x hx
    exact (isIntegrallyClosedIn_iff.mp h).2 hx.isIntegral
  · intro h
    exact isIntegrallyClosedIn_iff.mpr ⟨(algebraMap k A).injective, fun hx ↦ h _ hx.isAlgebraic⟩

end TauCeti

namespace IsIntegrallyClosedIn

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsIntegrallyClosedIn R A]

end IsIntegrallyClosedIn

namespace Subring

variable {A B : Type*} [CommRing A] [CommRing B]

end Subring

variable {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]

namespace TauCeti

end TauCeti
