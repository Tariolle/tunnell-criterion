/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Wentao Li
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Gram
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.LinearAlgebra.IntegralLattice.Signature
public import TauCeti.LinearAlgebra.IntegralLattice.Scaling
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Cardinality
public import TauCeti.LinearAlgebra.IntegralLattice.Dual.Finiteness
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Int.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic


/-!
The lattice `rankOne a` is `ℤ ⊂ ℚ` with bilinear form `B(x,y) = axy`, for any integer `a`.
Integer representatives evaluate the integral form as `akl` and the integral norm as `ak²`.
Its rank is one, its signed determinant is `a`, and it is even exactly when `a` is even.
It is unimodular exactly when `a` is a unit. The sign of `a` determines definiteness and
signature, including the degenerate zero form.

This family includes odd lattices as well as the root lattices `A₁ = ⟨2⟩` and `⟨-2⟩`.
Duality, the cyclic discriminant group, and the level are computed in
`TauCeti.LinearAlgebra.IntegralLattice.RankOne.Discriminant`.

* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

namespace TauCeti.IntegralLattice

open Module

private def rankOneMatrix (a : ℤ) : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ ↦ a

private theorem isSymm_rankOneMatrix (a : ℤ) : (rankOneMatrix a).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  rfl

/-- The integral lattice `⟨a⟩`: the integers in `ℚ`, with `B(1,1) = a`.
The parameter may vanish, giving a degenerate lattice of rank one. -/
noncomputable def rankOne (a : ℤ) : IntegralLattice ℚ :=
  ofGramMatrix (Basis.singleton (Fin 1) ℚ) (rankOneMatrix a) (isSymm_rankOneMatrix a)

/-- The carrier of `⟨a⟩` consists of the integers. -/
@[simp]
theorem mem_rankOne_carrier_iff (a : ℤ) (x : ℚ) :
    x ∈ (rankOne a).carrier ↔ ∃ z : ℤ, (z : ℚ) = x := by
  classical
  rw [rankOne, ofGramMatrix_carrier, Module.Basis.mem_span_iff_repr_mem]
  simp [Basis.singleton_repr]

/-- The bilinear form of `⟨a⟩` is `axy`. -/
@[simp]
theorem rankOne_form_apply (a : ℤ) (x y : ℚ) : (rankOne a).form x y = a * x * y := by
  let _ : DecidableEq (Fin 1) := Classical.decEq _
  rw [rankOne, ofGramMatrix_form, Matrix.toBilin_apply]
  simp only [Fin.sum_univ_one, Basis.singleton_repr, Matrix.map_apply, rankOneMatrix,
    eq_intCast]
  ring

/-- The lattice `⟨a⟩` is even exactly when `a` is even. -/
@[simp]
theorem isEven_rankOne_iff (a : ℤ) : (rankOne a).IsEven ↔ Even a := by
  rw [rankOne, isEven_ofGramMatrix_iff]
  simp [rankOneMatrix]

/-- The rank-one lattice `⟨2m⟩` is even for every integer `m`. -/
theorem isEven_rankOne_two_mul (m : ℤ) : (rankOne (2 * m)).IsEven :=
  (isEven_rankOne_iff _).mpr (even_two_mul m)

/-- The signed determinant of `⟨a⟩` is `a`. -/
@[simp]
theorem rankOne_determinant (a : ℤ) : (rankOne a).determinant = a := by
  rw [rankOne, determinant_ofGramMatrix]
  simp [rankOneMatrix]

/-- The nonnegative discriminant of `⟨a⟩` is `|a|`. -/
@[simp]
theorem rankOne_discriminant (a : ℤ) : (rankOne a).discriminant = a.natAbs := by
  rw [discriminant_def, rankOne_determinant]

/-- Nonzero parameters give nondegenerate rank-one lattices. -/
instance instIsNondegenerateRankOne (a : ℤ) [NeZero a] : (rankOne a).IsNondegenerate := by
  exact ⟨(rankOne a).determinant_ne_zero_iff.mp (by simpa using NeZero.ne a)⟩

/-- The rank-one Gram-matrix lattice on the standard basis of `ℚ` with entry `a` is `⟨a⟩`. -/
theorem ofGramMatrix_singleton_eq_rankOne (a : ℤ) {c : ℤ} (hc : c = a)
    (h : (Matrix.of fun (_ _ : Fin 1) ↦ c).IsSymm) :
    ofGramMatrix (Basis.singleton (Fin 1) ℚ) (Matrix.of fun _ _ ↦ c) h = rankOne a := by
  subst c
  have hmatrix : (Matrix.of fun (_ _ : Fin 1) ↦ a) = rankOneMatrix a := by
    ext _ _
    simp only [Matrix.of_apply, rankOneMatrix]
  simp only [rankOne, hmatrix]

/-- `⟨a⟩` is the negative of `⟨-a⟩`. -/
theorem rankOne_eq_neg_rankOne_neg (a : ℤ) : rankOne a = -rankOne (-a) := by
  refine IntegralLattice.ext ?_ ?_
  · ext x
    simp [neg_carrier]
  · refine LinearMap.BilinForm.ext fun x y ↦ ?_
    simp only [neg_form, LinearMap.neg_apply, rankOne_form_apply]
    push_cast
    ring

/-- A positive parameter gives a positive definite rank-one lattice. -/
theorem isPosDef_rankOne {a : ℤ} (ha : 0 < a) : (rankOne a).IsPosDef := by
  rw [(rankOne a).isPosDef_iff]
  intro x hx
  rw [rankOne_form_apply]
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  nlinarith [sq_pos_of_ne_zero hx]

/-- A negative parameter gives a negative definite rank-one lattice. -/
theorem isNegDef_rankOne {a : ℤ} (ha : a < 0) : (rankOne a).IsNegDef := by
  rw [(rankOne a).isNegDef_iff]
  intro x hx
  rw [rankOne_form_apply]
  have haq : (a : ℚ) < 0 := by exact_mod_cast ha
  nlinarith [sq_pos_of_ne_zero hx]

/-- Positive rank-one lattices have signature `(1,0,0)`. -/
theorem rankOne_signature_of_pos {a : ℤ} (ha : 0 < a) : (rankOne a).signature = (1, 0, 0) := by
  have hvanish := (rankOne a).isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero.mp
    (isPosDef_rankOne ha)
  have hsum := (rankOne a).signature_sum_eq_finrank
  simp only [Module.finrank_self] at hsum
  simp only [signature, Prod.mk.injEq]
  omega

/-- Negative rank-one lattices have signature `(0,0,1)`. -/
theorem rankOne_signature_of_neg {a : ℤ} (ha : a < 0) : (rankOne a).signature = (0, 0, 1) := by
  have hvanish := (rankOne a).isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero.mp
    (isNegDef_rankOne ha)
  have hsum := (rankOne a).signature_sum_eq_finrank
  simp only [Module.finrank_self] at hsum
  simp only [signature, Prod.mk.injEq]
  omega

end TauCeti.IntegralLattice
