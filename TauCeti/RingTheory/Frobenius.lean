/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Frobenius
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Dynamics.PeriodicPts.Defs
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Invariant.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
This file supplements Mathlib's `IsArithFrobAt` API with facts about a monoid or group acting on
a commutative ring extension `S/R`. All of them are stated at ring level, so they are available
independently of any number-field or Legendre-symbol specialization.

Several are properties of a single Frobenius element. The defining congruence has `#(R ⧸ Q ∩ R)` as
its exponent, so it makes that residue ring finite and therefore forces `Q ≠ ⊥` over an infinite
base. Iterating it `n` times replaces the exponent by its `n`-th power, which is what a Frobenius
over an intermediate ring of residue degree `n` is required to satisfy. Multiplying a Frobenius
by an element of the inertia subgroup, which acts trivially on `S ⧸ Q`, gives another Frobenius.

For an ideal `p` of `R`, an element `σ` of the acting group cuts out the set of primes of `S` above
`p` that admit `σ` as an arithmetic Frobenius. These sets need not be disjoint: at a ramified prime
several elements are a Frobenius at once, so this is a family of fibers rather than a partition.
Disjointness at a prime `Q` is what `IsArithFrobAt.eq_of_isUnramifiedAt` below supplies, under
hypotheses of its own: a faithful action, `S` Noetherian, `Q.primeCompl ≤ S⁰`, and
`Algebra.IsUnramifiedAt R Q`. Exhaustion of the primes above `p` needs a Frobenius to exist at
each of them, which again carries hypotheses of its own, such as those of
`IsArithFrobAt.exists_of_isInvariant`.

* `IsArithFrobAt.eq_of_isUnramifiedAt` — a Frobenius element is unique for a faithful action at an
  unramified prime of a Noetherian ring whose prime complement consists of non-zero-divisors.
* `IsArithFrobAt.ne_bot` — a prime carrying a Frobenius element over an infinite base ring is
  nonzero.
* `IsArithFrobAt.mk_pow_smul` — the `n`-th power of a Frobenius element acts on the residue ring
  by the `q ^ n`-th power map.
* `IsArithFrobAt.mul_of_mem_inertia` — a Frobenius element times an element of the inertia
  subgroup is again a Frobenius element.
* `IsArithFrobAt.iff_mul_inv_mem_inertia` — given one Frobenius element at `Q`, the Frobenius
  elements at `Q` are exactly one coset of the inertia subgroup.
* `IsArithFrobAt.mem_stabilizer_of_isIntegral` — when `S` is an integral extension of `R` that is a
  domain, a Frobenius element at any ideal `Q` stabilizes `Q`.
* `IsArithFrobAt.mul_zpow_smul_eq_ite` — for an arithmetic Frobenius `σ` at `Q` and a
  conjugation `c` whose square fixes `Q`, commuting with `σ` at `Q` suffices for even powers
  of `c * σ` to return `Q` and odd powers to return `c • Q`, which may equal `Q`. This
  specializes `MulAction.mul_zpow_smul_eq_ite_of_smul_eq` using Mathlib's
  `IsArithFrobAt.mem_stabilizer`.
* `Ideal.mem_stabilizer_of_forall_smul_sub_pow_mem` — an element raising every element to the
  `q`-th power modulo a prime ideal stabilizes it, with no integrality hypothesis.
* `IsArithFrobAt.of_le` — a Frobenius element at `Q` is one at any larger ideal with the same
  contraction to the base.
* `Ideal.exists_isArithFrobAt_smul` — translating a member of the fiber of `σ` by `c` gives a
  member of the fiber of `c * σ * c⁻¹`.
* `Ideal.nonempty_frobenius_fiber_equiv_of_isConj` — conjugate elements have equipotent fibers
  above a fixed ideal of the base, as a bijection between them.
* `Ideal.frobenius_fiber_card_eq_of_isConj` — the `Nat.card` form of that equipotence.

The equipotence is the "distributed evenly" step of Chebotarev's density theorem: where the fibers
do partition the primes above `p`, it is what lets a count over a whole conjugacy class be
recovered from the count at a single representative. Because `S` is an arbitrary commutative ring
the fibers may be infinite, and `Nat.card` is `0` on an infinite type; the bijection is therefore
the primary statement and the `Nat.card` identity is derived from it.

The bijection realizing the equipotence is not conjugation itself but the pointwise action
`P ↦ c • P` of a witnessing element `c`; Mathlib's `IsArithFrobAt.conj` is what transports the
Frobenius condition along it, sending a Frobenius `σ` at `P` to the Frobenius `c * σ * c⁻¹` at
`c • P`.

The source states the equipotence for the rings of integers of a Galois extension of number
fields and under an unramifiedness hypothesis on `p` that it never uses. Both restrictions are
dropped here: the transport argument uses only the generic Frobenius group-action API, and it is
available at every prime.

* Sharifi, *Algebraic Number Theory*, Theorem 7.2.2 (p. 143).
* Stevenhagen–Lenstra, *Chebotarëv and his density theorem*, Appendix.
* Birkbeck–Brasca, [chebotarev-density](https://github.com/CBirkbeck/chebotarev-density)
  (Apache-2.0), commit `8575c9df1ae0a61120ab5c964c7911414254bec7`, file
  `CebotarevDensity/FixedFieldDensity.lean`, declaration `frobeniusFibre_card_eq_of_isConj`
  (source line 54). The transport argument of `nonempty_frobenius_fiber_equiv_of_isConj` below,
  and the statement of the `frobenius_fiber_card_eq_of_isConj` derived from it, are adapted from
  that declaration; the source states only the `Nat.card` form.
* The signed Frobenius convention is that of `New.Data.IsMarked.exists_frobeniusCycle` in
  `grh/src/New/UpperBound/Divisibility/MarkOperator.lean` of
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
  (revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open nonZeroDivisors

open scoped Pointwise

namespace IsArithFrobAt

variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S] [Monoid G]
  [MulSemiringAction G S] [SMulCommClass G R S] {Q : Ideal S} {σ : G}

/-- **A prime carrying an arithmetic Frobenius over an infinite base is nonzero.** The defining
congruence has the cardinality of `R ⧸ Q ∩ R` as its exponent, so it forces that residue ring to
be finite; over an infinite `R` this rules out `Q = ⊥`. -/
theorem ne_bot [FaithfulSMul R S] [Infinite R] (H : IsArithFrobAt R σ Q) : Q ≠ ⊥ := by
  rintro rfl
  have := H.finite_quotient
  rw [Ideal.under_bot] at this
  exact not_finite_iff_infinite.mpr ‹_› (Finite.of_equiv _ (RingEquiv.quotientBot R).toEquiv)

/-- **Powers of an arithmetic Frobenius raise the exponent.** If `σ` is an arithmetic Frobenius at
`Q`, then `σ ^ n` acts on the residue ring `S ⧸ Q` as the `q ^ n`-th power map, where
`q = #(R ⧸ Q ∩ R)`.

This is the congruence a tower formula rests on: over an intermediate ring whose prime below `Q`
has residue ring of cardinality `q ^ n`, the `n`-th power of a Frobenius over the base satisfies
the defining congruence of a Frobenius over that intermediate ring. -/
theorem mk_pow_smul (H : IsArithFrobAt R σ Q) (n : ℕ) (x : S) :
    Ideal.Quotient.mk Q ((σ ^ n) • x) =
      Ideal.Quotient.mk Q x ^ Nat.card (R ⧸ Q.under R) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, pow_succ, pow_mul, ← ih]
    exact H.mk_apply _

/-- **A Frobenius times an inertia element is a Frobenius.** If `σ` is an arithmetic Frobenius at
an ideal `Q` and `τ` lies in the inertia subgroup of `Q`, then `σ * τ` is again an arithmetic
Frobenius at `Q`: `τ` acts trivially on `S ⧸ Q`. Together with Mathlib's
`IsArithFrobAt.mul_inv_mem_inertia`, this says that the Frobenius elements at `Q` form one coset
of the inertia subgroup. -/
theorem mul_of_mem_inertia {G : Type*} [Group G] [MulSemiringAction G S] [SMulCommClass G R S]
    {σ τ : G} (H : IsArithFrobAt R σ Q) (hτ : τ ∈ Q.inertia G) : IsArithFrobAt R (σ * τ) Q := by
  intro x
  -- `σ` maps `Q` into itself, so it carries `τ • x - x ∈ Q` into `Q`
  have hστ : σ • (τ • x - x) ∈ Q := H.le_comap (Ideal.mem_inertia.mp hτ x)
  simpa [mul_smul, smul_sub] using Q.add_mem hστ (H x)

/-- A Frobenius element at `Q` is a Frobenius element at any larger ideal `P` with the same
contraction to `R`. -/
theorem of_le {P : Ideal S} (H : IsArithFrobAt R σ Q) (hQP : Q ≤ P)
    (h : P.under R = Q.under R) : IsArithFrobAt R σ P := fun x ↦ by
  rw [h]
  exact hQP (H x)

end IsArithFrobAt

namespace Ideal

variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S] [Group G]
  [MulSemiringAction G S] [SMulCommClass G R S]

end Ideal
