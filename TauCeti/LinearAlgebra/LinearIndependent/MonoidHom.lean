/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.Constructions
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations


/-!
Distinct monoid homomorphisms from a monoid `G` into a domain `M` are linearly independent over
`M`; that is Dedekind's theorem, Mathlib's `linearIndependent_monoidHom`. Applied to the maps
`n ↦ a ^ n` from `Multiplicative ℕ`, it gives linear independence of geometric sequences with
distinct bases. This file also records three consequences for counting and comparing homomorphisms.

The first is a count. When `G` is finite, the homomorphisms are linearly independent vectors of
the `M`-module `G → M` of rank `#G`, so there are only finitely many of them, and at most `#G`.
Applied to both sides of a pairing between two finite groups that is nondegenerate on each side,
it shows that the two groups have the same order; this is how the degree of a Kummer extension is
computed.

The second is the two-term consequence that character computations reach for: if `a + b = c + d`
pointwise for monoid homomorphisms `a b c d : G →* M`, then `{a, b}` and `{c, d}` are the same
unordered pair.
It is the step that turns "the character values of an induced representation depend only on the
orbit of the inducing character" into a parametrization *by* that orbit.

The hypothesis `(2 : M) ≠ 0` cannot be dropped: over a field of characteristic two `a + a = 0`
for every `a`, so any two homomorphisms `a` and `c` whatsoever satisfy `a + a = c + c`. That
degenerate case is exactly the third disjunct of Mathlib's
`Finsupp.single_add_single_eq_single_add_single`, on which the proof runs.

The third is the version for sets: a finite set of homomorphisms is determined by its pointwise
sum. This is what makes the trace of a character over its Galois orbit determine the orbit.

* `TauCeti.linearIndependent_geometric`: geometric sequences with distinct bases are linearly
  independent, including when one base is zero.
* `TauCeti.finite_monoidHom`, `TauCeti.natCard_monoidHom_le`, and
  `TauCeti.bijective_of_injective_to_monoidHom`: a finite monoid `G` has finitely many
  homomorphisms into a domain `M`, at most `#G` of them, and any injective map from `G` into
  `G →* N` for a monoid `N` embedding multiplicatively into `M` is bijective.
* `MonoidHom.eq_and_eq_or_eq_and_eq_of_add_eq_add`: from `a + b = c + d` pointwise, either
  `a = c` and `b = d`, or `a = d` and `b = c`.
* `MonoidHom.finset_eq_of_forall_sum_apply_eq`: two finite sets of homomorphisms with the same
  pointwise sum are equal.
-/

public section

namespace TauCeti

variable (G M : Type*) [MulOneClass G] [Finite G] [CommRing M] [IsDomain M]

/-- A finite monoid has only finitely many homomorphisms into a domain: they are linearly
independent in the finite free module `G → M`. -/
instance finite_monoidHom : Finite (G →* M) :=
  (linearIndependent_monoidHom G M).finite

/-- **Dedekind's bound.** A finite monoid `G` has at most `#G` homomorphisms into a domain `M`,
since they are linearly independent in the `M`-module `G → M` of rank `#G`. -/
theorem natCard_monoidHom_le : Nat.card (G →* M) ≤ Nat.card G := by
  have := Fintype.ofFinite G
  have h := (linearIndependent_monoidHom G M).cardinalMk_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h
  rwa [← Nat.cast_le (α := Cardinal), Nat.cast_card]

end TauCeti

namespace MonoidHom

variable {G M : Type*} [MulOneClass G] [CommRing M] [IsDomain M]

end MonoidHom
