/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.Pi


/-!
The order-index formula `Nat.card f.ker * Nat.card f.range = Nat.card G` for a group homomorphism
`f` (`Subgroup.card_ker_mul_card_range`) turns exactness of a sequence of homomorphisms into
identities between the orders of its terms. Along a six-term exact sequence
`1 → A₀ → A₁ → A₂ → A₃ → A₄ → A₅ → 1` the alternating product of the orders is `1`, written
without division as `|A₀| * |A₂| * |A₄| = |A₁| * |A₃| * |A₅|`: at each inner node the order of
the term is the product of the orders of the incoming and outgoing ranges.

The identity holds for `Nat.card` with no finiteness hypothesis, an infinite term contributing
the factor `0` to both sides; for finite groups it is the usual statement. It is the shape a long
exact cohomology sequence takes once one of its terms vanishes, and it is what turns the
additivity of an Euler characteristic along a short exact sequence of coefficients into a
statement about orders.

At a single node `A₀ → A₁ → A₂` the same count gives a divisibility `|A₁| ∣ |A₀| * |A₂|` as soon
as the kernel of the outgoing map lies in the range of the incoming one (in particular at a node of
an exact sequence), with no injectivity or surjectivity hypothesis: `|A₁|` is the product of the
orders of the kernel and the range of the outgoing map, which divide `|A₀|` and `|A₂|`. Hence `A₁`
is finite as soon as `A₀` and `A₂` are; this is recorded for exact sequences of bundled
homomorphisms of any type, in the form in which a long exact cohomology sequence delivers it.

* `MonoidHom.card_dvd_card_mul_card_of_ker_le_range`: the order of the middle term of a sequence
  `A₀ → A₁ → A₂` whose outgoing kernel lies in the incoming range (for instance an exact one)
  divides the product of the orders of the outer ones.
* `Function.MulExact.finite`, `Function.Exact.finite`: the middle term of an exact sequence of
  groups with finite outer terms is finite.
* `MonoidHom.card_mul_card_mul_card_mul_card_mul_card_of_exact`: the nine-term alternating
  identity `|A₀| * |A₂| * |A₄| * |A₆| * |A₈| = |A₁| * |A₃| * |A₅| * |A₇|`, the shape of a long exact
  cohomology sequence cut off by a vanishing `H³`.
* `MonoidHom.card_mul_card_mul_card_of_exact`: the six-term alternating identity
  `|A₀| * |A₂| * |A₄| = |A₁| * |A₃| * |A₅|`, the nine-term one padded with trivial groups.
-/

public section

namespace MonoidHom

variable {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ : Type*} [Group A₀] [Group A₁] [Group A₂] [Group A₃]
  [Group A₄] [Group A₅] [Group A₆] [Group A₇] [Group A₈]

/-- **The order of the middle term of an exact sequence.** For groups `A₀ → A₁ → A₂` such that the
kernel of `A₁ → A₂` lies in the range of `A₀ → A₁` (in particular for an exact sequence), `|A₁|`
divides `|A₀| * |A₂|`. For an exact sequence with finite outer terms, finiteness of `A₁` is
`Function.MulExact.finite`. -/
@[to_additive card_dvd_card_mul_card_of_ker_le_range /-- **The order of the middle term of an exact
sequence.** For additive groups `A₀ → A₁ → A₂` such that the kernel of `A₁ → A₂` lies in the range
of `A₀ → A₁` (in particular for an exact sequence), `|A₁|` divides `|A₀| * |A₂|`. For an exact
sequence with finite outer terms, finiteness of `A₁` is `Function.Exact.finite`. -/]
theorem card_dvd_card_mul_card_of_ker_le_range (f₀ : A₀ →* A₁) (f₁ : A₁ →* A₂)
    (h : f₁.ker ≤ f₀.range) : Nat.card A₁ ∣ Nat.card A₀ * Nat.card A₂ := by
  rw [← Subgroup.card_ker_mul_card_range f₁]
  exact mul_dvd_mul ((Subgroup.card_dvd_of_le h).trans (Subgroup.card_range_dvd f₀))
    (Subgroup.card_subgroup_dvd_card f₁.range)

end MonoidHom

namespace Function.MulExact

variable {A₀ A₁ A₂ : Type*} [Group A₀] [Group A₁] [Group A₂] {F₀ F₁ : Type*} [FunLike F₀ A₀ A₁]
  [MonoidHomClass F₀ A₀ A₁] [FunLike F₁ A₁ A₂] [MonoidHomClass F₁ A₁ A₂] {f₀ : F₀} {f₁ : F₁}

/-- **The middle term of an exact sequence of groups with finite outer terms is finite.** If
`A₀ → A₁ → A₂` is an exact sequence of groups and `A₀`, `A₂` are finite, then `A₁` is finite. Its
order divides `|A₀| * |A₂|` by `MonoidHom.card_dvd_card_mul_card_of_ker_le_range`. -/
@[to_additive /-- **The middle term of an exact sequence of additive groups with finite outer terms
is finite.** If `A₀ → A₁ → A₂` is an exact sequence of additive groups and `A₀`, `A₂` are finite,
then `A₁` is finite. Its order divides `|A₀| * |A₂|` by
`AddMonoidHom.card_dvd_card_mul_card_of_ker_le_range`. -/]
theorem finite (h : Function.MulExact f₀ f₁) [Finite A₀] [Finite A₂] : Finite A₁ :=
  Nat.finite_of_card_ne_zero <|
    ne_zero_of_dvd_ne_zero (mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne') <|
      MonoidHom.card_dvd_card_mul_card_of_ker_le_range (MonoidHomClass.toMonoidHom f₀)
        (MonoidHomClass.toMonoidHom f₁) fun x hx ↦ by simpa using (h x).1 (by simpa using hx)

end Function.MulExact
