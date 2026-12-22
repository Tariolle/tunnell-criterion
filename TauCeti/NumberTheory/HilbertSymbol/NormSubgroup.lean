/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.Algebra.QuadraticAlgebra.AlgHom
public import TauCeti.GroupTheory.Index.Indicator
public import TauCeti.NumberTheory.HilbertSymbol.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Representation
import Mathlib.Tactic.LinearCombination
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.QuadraticAlgebra.Basic
public import Backport.Patch.Mathlib.Algebra.Squarefree.Basic
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations


/-!
For `a : R` over a commutative ring `R`, this file packages the unit norms from the quadratic
algebra `R[√a] = QuadraticAlgebra R a 0` as a subgroup of `Rˣ`. Over a field the norm-equation
Hilbert symbol is exactly the sign indicator of this subgroup.

This separates the ring-generic group theory from the arithmetic input used over a
nonarchimedean local field. Once the quadratic norm subgroup is known to have index two, its
sign indicator is multiplicative, which is the group-theoretic step in the
bimultiplicativity of the local Hilbert symbol, and it takes the value `-1` off the subgroup,
which is the group-theoretic step in the nondegeneracy of that symbol.

The diagonal entry of the symbol, `TauCeti.hilbertSymbol_self`, needs no arithmetic input at
all: the norm subgroup for the radicand `a` contains the norm `-a` of the square-root generator,
so it contains `a` exactly when it contains `-1`.

The subgroup contains every square and, when `a` is a unit, `-a`, the norm of the square-root
generator; when `2` is invertible and `a` is a square unit, it is the whole unit group
(`TauCeti.quadraticNormSubgroup_eq_top_of_isSquare`). Thus its index may be computed in the
square-class group, as in O'Meara, *Introduction to Quadratic Forms*, §63A.

The unit values of a binary diagonal form `⟨a, b⟩` are the coset `a N` of the norm subgroup `N`
of its discriminant algebra `R[√(-a b)]`
(`TauCeti.mem_unitValueSet_binary_iff_mul_mem_quadraticNormSubgroup`); this is how the norm
subgroup computes the spinor norms of binary forms. In particular the unit values of the norm form
`⟨1, -b⟩` of the quadratic algebra `K[√b]` are the units `c` with `(b, c) = 1`
(`TauCeti.mem_unitValueSet_binary_one_neg_iff_hilbertSymbol_eq_one`); this algebra is the field
`K(√b)` only when `b` is not a square.
-/

public section
noncomputable section

namespace TauCeti

section CommRing

variable {R : Type*} [CommRing R]

/-- The norm on the units of the quadratic algebra `R[√a]`, with values in `Rˣ`. -/
noncomputable def quadraticNormHom (a : R) :
    (QuadraticAlgebra R a 0)ˣ →* Rˣ :=
  Units.map (QuadraticAlgebra.norm (R := R) (a := a) (b := 0))

/-- The quadratic norm homomorphism evaluates to the quadratic-algebra norm. -/
@[simp]
theorem quadraticNormHom_apply (a : R) (z : (QuadraticAlgebra R a 0)ˣ) :
    ((quadraticNormHom a z : Rˣ) : R) =
      (z : QuadraticAlgebra R a 0).norm :=
  by simp [quadraticNormHom]

/-- The subgroup of `Rˣ` consisting of unit norms from `R[√a]`. -/
noncomputable def quadraticNormSubgroup (a : R) : Subgroup Rˣ :=
  (quadraticNormHom a).range

/-- Membership in the quadratic norm subgroup is the existence of a unit with the given norm. -/
@[simp]
theorem mem_quadraticNormSubgroup_iff (a : R) (b : Rˣ) :
    b ∈ quadraticNormSubgroup a ↔
      ∃ z : (QuadraticAlgebra R a 0)ˣ,
        (z : QuadraticAlgebra R a 0).norm = b := by
  rw [quadraticNormSubgroup, MonoidHom.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, (quadraticNormHom_apply a z).symm⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, Units.ext ?_⟩
    exact (quadraticNormHom_apply a z).trans hz

/-- An element of `R[√a]` whose norm is a unit already witnesses membership in the quadratic
norm subgroup, so no unit hypothesis on the witness is needed. -/
theorem mem_quadraticNormSubgroup_iff_exists_norm_eq (a : R) (b : Rˣ) :
    b ∈ quadraticNormSubgroup a ↔ ∃ z : QuadraticAlgebra R a 0, z.norm = b := by
  rw [mem_quadraticNormSubgroup_iff]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    have hz' : IsUnit z := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (hz ▸ b.isUnit)
    exact ⟨hz'.unit, by simpa using hz⟩

/-- **The values of a binary form are a coset of norms.** A unit `c` is represented by the binary
diagonal form `⟨a, b⟩` exactly when `a * c` is a norm from the discriminant algebra
`R[√(-a b)]`, because `a (a x² + b y²) = (a x)² + a b y²`. Over a field this says that the
nonzero values of `⟨a, b⟩` are the coset `a N` of the norm group `N` of `R[√(-a b)]`. -/
theorem mem_unitValueSet_binary_iff_mul_mem_quadraticNormSubgroup (a : Rˣ) (b : R) (c : Rˣ) :
    c ∈ QuadraticMap.unitValueSet (QuadraticMap.weightedSumSquares R ![(a : R), b]) ↔
      a * c ∈ quadraticNormSubgroup (-(a * b) : R) := by
  rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff,
    mem_quadraticNormSubgroup_iff_exists_norm_eq]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨⟨a * v 0, v 1⟩, ?_⟩
    simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul] at hv
    rw [QuadraticAlgebra.norm_def, Units.val_mul, ← hv]
    ring
  · rintro ⟨z, hz⟩
    refine ⟨![(a⁻¹ : Rˣ) * z.re, z.im], ?_⟩
    rw [QuadraticAlgebra.norm_def, Units.val_mul] at hz
    simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
    -- Divide the norm equation `z.re² + a b z.im² = a c` by `a`.
    linear_combination ((a⁻¹ : Rˣ) : R) * hz +
      (((a⁻¹ : Rˣ) : R) * z.re ^ 2 - b * z.im ^ 2 + c) * a.mul_inv

end CommRing

section Field

variable {K : Type*} [Field K]

/-- The Hilbert symbol is positive exactly on the quadratic norm subgroup. -/
@[simp]
theorem hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup (a b : Kˣ) :
    hilbertSymbol a b = 1 ↔ b ∈ quadraticNormSubgroup (a : K) := by
  rw [mem_quadraticNormSubgroup_iff, hilbertSymbol_eq_one_iff_exists_unit_norm_eq]

/-- **The values of the norm form.** The binary form `⟨1, -b⟩`, the norm form of the quadratic
algebra `K[√b]`, represents a unit `c` exactly when the Hilbert symbol `(b, c)` is `1`. -/
theorem mem_unitValueSet_binary_one_neg_iff_hilbertSymbol_eq_one (b c : Kˣ) :
    c ∈ QuadraticMap.unitValueSet (QuadraticMap.weightedSumSquares K ![1, -(b : K)]) ↔
      hilbertSymbol b c = 1 := by
  simpa using mem_unitValueSet_binary_iff_mul_mem_quadraticNormSubgroup 1 (-(b : K)) c

end Field

end TauCeti
