/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Tactic.Abel
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity


/-!
The element `-1` squares to `1`. A multiplicative map into a ring without zero divisors
therefore sends it to `1` or `-1`. This applies to ordinary ring-valued maps as well as to
unit-valued characters after composing with the coercion homomorphism.
Similarly, a ring homomorphism sends a square root of an integer `D` to a square root of `D`, and
a square root of `-1` to a square root of `-1`.

Any multiplicative map `f` from a unital magma into a (possibly non-associative) ring sends `1` to
an idempotent `f 1`, and the complementary idempotent `1 - f 1` annihilates every image `f a` on
both sides (`TauCeti.one_sub_map_one_mul_apply` and `TauCeti.apply_mul_one_sub_map_one`).
In a monoid-to-ring map, `a ↦ f a + (1 - f 1)` is a monoid homomorphism (`MulHom.unitize`): it
acts as `f` on the range of `f 1` and as the identity on the range of `1 - f 1`. This is how a
nonunital representation of a unital algebra still lets its invertible elements act by invertible
operators.

A ring homomorphism fixes natural number casts, so it preserves membership statements of the form
`n ^ k * x ∈ A`: if it maps `A` into `B`, then `n ^ k * x ∈ A` implies `n ^ k * f x ∈ B`. This
controls denominators under ring endomorphisms that preserve a subring, as in integrality arguments
for Hazewinkel's functional equation.

A ring equivalence `e : R ≃+* S` transports polynomial equations in both directions by applying
`e` and `e.symm`. In particular, it preserves solvability of the binary quadratic norm equation
`b = x² - a y²`, which transports Hilbert symbols and local and global quadratic norm equations
along field and completion isomorphisms.

* `TauCeti.map_neg_one_eq_one_or_eq_neg_one`: the image of `-1` is `1` or `-1`.
* `TauCeti.sq_map_of_sq_eq_intCast`: the image of a square root of an integer `D` is a square
  root of `D`.
* `TauCeti.mul_self_map_of_mul_self_eq_neg_one`: the image of a square root of `-1` is a square
  root of `-1`.
* `TauCeti.one_sub_map_one_mul_apply` and `TauCeti.apply_mul_one_sub_map_one`: `1 - f 1`
  annihilates `f a` on the left and right for any multiplicative map `f`.
* `MulHom.unitize`: the unitization `a ↦ f a + (1 - f 1)` of a multiplicative map from a monoid
  to a ring, which is a monoid homomorphism.
* `NonUnitalRingHom.unitsMap`: the induced group homomorphism `Kˣ →* Rˣ` (`Units.map
  f.toMulHom.unitize`) sending `u ↦ f u + (1 - f 1)` (equal to `1 + f (u - 1)` when `K` is a ring),
  with evaluation (`val_unitsMap`, `val_unitsMap_inv`, `val_unitsMap_eq_one_add_sub`),
  functoriality (`unitsMap_id`, `unitsMap_comp`), unital compatibility
  (`RingHom.unitsMap_toNonUnitalRingHom`), and injectivity (`unitsMap_injective`).
* `TauCeti.val_inv_add_map_val_inv`: for a ring endomorphism `σ` of a commutative semiring,
  `z⁻¹ + σ z⁻¹ = (z + σ z) * (z⁻¹ * σ z⁻¹)` for every unit `z`.
* `Set.MapsTo.natCast_pow_mul_apply_mem`: if a ring homomorphism `f` maps `A` into `B`, then
  `n ^ k * x ∈ A` implies `n ^ k * f x ∈ B`.
* `Set.MapsTo.ringHom_pow`: if a ring endomorphism `f` maps `A` into itself, so does `f ^ n`.
* `RingEquiv.exists_eq_sq_sub_mul_sq_map_iff`: a ring equivalence preserves solvability of
  `b = x² - a y²`.
* `RingHom.toMonoidHom_comp`: converting a composite ring homomorphism to a monoid homomorphism
  gives the composite of the converted monoid homomorphisms.
* `RingHom.isDomain_of_forall_map_pow_mul_map_pow_eq_one`: a nontrivial ring admitting two
  homomorphisms into a nontrivial commutative semiring satisfying `g x ^ d * g' x ^ n = 1`
  (`d ≠ 0 ∨ n ≠ 0`) on nonzero elements is a domain.

`NonUnitalRingHom.unitsMap` is adapted from `New.unitsMapNonUnital` in
`grh/src/Lib/General/Measure/HaarModulus.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/Measure/HaarModulus.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to semiring sources and
expressed via `MulHom.unitize`.
-/

public section

namespace TauCeti

end TauCeti

namespace Set.MapsTo

end Set.MapsTo

namespace MulHom

variable {M R : Type*} [MulOneClass M] [NonAssocRing R]

end MulHom

namespace NonUnitalRingHom

section Semiring

variable {K R S : Type*} [Semiring K] [Ring R] [Ring S]

end Semiring

section Ring

variable {K R : Type*} [Ring K] [Ring R]

end Ring

end NonUnitalRingHom

namespace RingEquiv

-- Not `@[simp]`: the left-hand side is headed by `Exists`, which would index under a wildcard key.
/-- A ring isomorphism preserves solvability of the binary quadratic norm equation
`b = x² - a y²`. -/
theorem exists_eq_sq_sub_mul_sq_map_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (a b : R) :
    (∃ x y : S, e b = x ^ 2 - e a * y ^ 2) ↔ ∃ x y : R, b = x ^ 2 - a * y ^ 2 := by
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨e.symm x, e.symm y, e.injective (by simpa using h)⟩
  · rintro ⟨x, y, h⟩
    exact ⟨e x, e y, by simp [h]⟩

end RingEquiv

namespace RingHom

end RingHom
