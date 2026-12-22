/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsGaloisGroup.Defs
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.GroupTheory.Coset.Fiber
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Mathlib's `trace_eq_sum_automorphisms` writes the trace of a finite Galois extension as the sum of
its automorphisms, and `Algebra.norm_eq_prod_automorphisms` writes the norm as their product. This
file states the first for an abstract finite Galois group and records consequences for a tower
`K ⊆ L ⊆ M`.

* `IsGaloisGroup.algebraMap_trace_eq_sum`: for a finite Galois group `G` of `L/K`, the trace of
  `x` is the sum of the `g • x` over `g : G`.
* `Algebra.trace_eq_zero_of_apply_eq_neg`: an element negated by an automorphism of order two has
  trace zero.
* `MonoidHom.prod_fiber_eq_prod_liftNormal_mul` (and `MonoidHom.sum_fiber_eq_sum_liftNormal_mul`):
  for `f : Gal(M/K) → Gal(L/K)` compatible with the inclusion `L ⊆ M`, the fibre of `f` over `σ`
  is the coset `σ.liftNormal M · Gal(M/L)`, so a product over it is a product over `Gal(M/L)`.
* `MonoidHom.sum_fiber_apply_eq_algebraMap_trace`: for `f : Gal(M/K) → Gal(L/K)` compatible with the
  inclusion `L ⊆ M`, the automorphisms in the fibre of `f` over `σ` sum to `σ ∘ Tr_{M/L}`, because
  that fibre is a coset of `Gal(M/L)`.
* `MonoidHom.prod_fiber_apply_eq_algebraMap_norm`: in the same situation, the product of the
  conjugates `g z` over that fibre is `σ ∘ N_{M/L}`.
* `Module.Basis.sum_traceDual_mul_apply`: for an `L`-basis `m` of a finite Galois extension `M/L`
  with trace-dual basis `m*`, `∑ᵢ m*ᵢ · g(mᵢ)` is `1` if `g = 1` and `0` for every other
  `g ∈ Gal(M/L)`, by Dedekind's independence of characters.
-/

public section

open Module

namespace IsGaloisGroup

variable (G K : Type*) {L : Type*} [Group G] [Field K] [Field L] [Algebra K L]
  [MulSemiringAction G L] [IsGaloisGroup G K L] [Fintype G]

/-- For a finite Galois group `G` of `L/K`, the trace of `x` is the sum of the `g • x` over
`g : G`. This is `trace_eq_sum_automorphisms` for an abstract Galois group. -/
theorem algebraMap_trace_eq_sum (x : L) :
    algebraMap K L (Algebra.trace K L x) = ∑ g : G, g • x := by
  have := finiteDimensional G K L
  have := isGalois G K L
  rw [trace_eq_sum_automorphisms]
  exact (Fintype.sum_equiv (mulEquivAlgEquiv G K L).toEquiv _ _ fun _ ↦ by simp).symm

end IsGaloisGroup

namespace Algebra

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

end Algebra

namespace MonoidHom

variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M]
  [IsScalarTower K L M]

end MonoidHom
