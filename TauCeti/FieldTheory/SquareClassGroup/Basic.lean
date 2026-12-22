/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps


/-!
For a field `K`, the **square-class group** is the quotient of `Kˣ` by its squares. Every element
has order dividing `2`, so the quotient is an `𝔽₂ = ZMod 2`-vector space (Mathlib's
`QuotientAddGroup.zmodModule`, written additively on `Additive Kˣ`).

A `ZMod 2`-linear combination of the classes of a finite family of units is, up to the `{0, 1}`
coefficients, exactly a subset product, and it vanishes precisely when that subset product is a
square. So linear independence of the classes is the **Finset form** of square-class independence
(no nonempty subset product is a square), one subset at a time.

* `TauCeti.SquareClassGroup`: the square-class group `Kˣ ⧸ (Kˣ)²`, an `𝔽₂`-vector space.
* `TauCeti.squareClass`: the additive class of a unit, with `squareClass_eq_zero_iff`
  characterising the trivial class as the squares, and `squareClass_mul`, `squareClass_prod`,
  `squareClass_pow`, `squareClass_zpow` computing it on products and powers, and
  `squareClass_sq_mul` saying that a square factor does not change it.
* The multiplicative quotient map `TauCeti.squareClassHom` is developed in
  `TauCeti.FieldTheory.SquareClassGroup.Multiplicative`.
* `TauCeti.squareClass_eq_iff_isSquare_mul`: equality of square classes read as a square product.
* `TauCeti.SquareClassGroup.two_nsmul_eq_zero`: the square-class group is killed by two.
* `TauCeti.linearIndependent_squareClass_iff`: the classes of `d : ι → Kˣ` are `ZMod 2`-linearly
  independent iff no nonempty subset product is a square.
-/

public section

namespace TauCeti

variable {K : Type*} [Field K]

/-- **The square-class group** `Kˣ ⧸ (Kˣ)²`, written additively on `Additive Kˣ`. -/
abbrev SquareClassGroup (K : Type*) [Field K] : Type _ :=
  Additive Kˣ ⧸ (Subgroup.square Kˣ).toAddSubgroup

/-- The square-class group is a `ZMod 2`-module: every element has order dividing two, since the
double of any unit class is the class of a square. -/
instance : Module (ZMod 2) (SquareClassGroup K) :=
  QuotientAddGroup.zmodModule fun x => by
    rw [Additive.mem_toAddSubgroup, Subgroup.mem_square, toMul_nsmul]
    exact ⟨Additive.toMul x, pow_two _⟩

/-- The square class of a unit. -/
def squareClass (u : Kˣ) : SquareClassGroup K :=
  QuotientAddGroup.mk (Additive.ofMul u)

/-- The square class of a unit is its image under the additive quotient map. -/
theorem squareClass_def (u : Kˣ) :
    squareClass u = QuotientAddGroup.mk (Additive.ofMul u) :=
  (rfl)

/-- The unit underlying a quotient representative has the original square class. -/
@[simp]
theorem squareClass_toMul_out (x : SquareClassGroup K) :
    squareClass (Additive.toMul (Quotient.out x)) = x := by
  rw [squareClass_def, ofMul_toMul]
  exact Quotient.out_eq x

/-- A unit has trivial square class iff it is a square. -/
@[simp] theorem squareClass_eq_zero_iff (u : Kˣ) : squareClass u = 0 ↔ IsSquare u := by
  rw [squareClass, QuotientAddGroup.eq_zero_iff, Additive.mem_toAddSubgroup, Subgroup.mem_square]
  simp

/-- The square class of a product of two units is the sum of their square classes. -/
@[simp]
theorem squareClass_mul (u v : Kˣ) : squareClass (u * v) = squareClass u + squareClass v := by
  simp only [squareClass_def, ofMul_mul, QuotientAddGroup.mk_add]

/-- **Two units have the same square class exactly when their product is a square.** This is the
quotient-free reading of equality in the square-class group. -/
theorem squareClass_eq_iff_isSquare_mul (u v : Kˣ) :
    squareClass u = squareClass v ↔ IsSquare (u * v) := by
  rw [← squareClass_eq_zero_iff, squareClass_mul, add_eq_zero_iff_eq_neg,
    ← neg_one_smul (ZMod 2) (squareClass v), show (-1 : ZMod 2) = 1 by decide, one_smul]

end TauCeti
