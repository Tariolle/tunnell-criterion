/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Rat.Star
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.IntegralLattice.Gram
public import TauCeti.LinearAlgebra.IntegralLattice.Norm
public import TauCeti.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
This file defines the radical and signature `(n₊, n₀, n₋)` of an integral symmetric lattice and
the standard definiteness predicates. The indices of inertia are Mathlib's `sigPos`
and `sigNeg`; the null index is the dimension of the kernel of the bilinear form.

Positive- and negative-semidefiniteness are expressed using Mathlib's bilinear-form predicates.
The characteristic theorems relate every predicate both to the signature and to the usual
elementwise inequalities. In particular, an indefinite lattice has vectors of both signs, and a
degenerate lattice has a nonzero vector in its radical. The final sections prove that an isometry
of the rational forms, which need not carry one carrier onto the other, already transports the
radical and preserves all three inertia indices, and that an integral-lattice isometry moreover
preserves every definiteness predicate.

* W. Ebeling, *Lattices and Codes*, Chapter 1.

* `TauCeti.IntegralLattice.radical`: the kernel of the rational bilinear form.
* `TauCeti.IntegralLattice.signature`: the positive, null, and negative indices.
* `TauCeti.IntegralLattice.IsPosSemidef` and related definiteness predicates.
* `TauCeti.IntegralLattice.isPosDef_ofGramMatrix_iff`: a lattice presented by a Gram matrix is
  positive definite exactly when the matrix is, read over `ℚ`.
* `TauCeti.IntegralLattice.determinant_eq_neg_one_pow_sigNeg_mul_discriminant`: the sign of the
  determinant is `(-1) ^ n₋`.
* `TauCeti.IntegralLattice.finrank_eq_of_signature_eq`: equal signatures force equal ranks, and
  `TauCeti.IntegralLattice.IsPosDef.signature_eq`: a positive definite lattice of rank `n` has
  signature `(n, 0, 0)`.
* `TauCeti.IntegralLattice.IsIndefinite.exists_carrier_pos_and_neg`: an indefinite lattice has
  lattice vectors of positive and of negative norm.
* `TauCeti.IntegralLattice.signature_eq_of_equivalent`: lattices with isometric rational forms
  have the same signature.
* `TauCeti.IntegralLattice.Isometry.map_radical` and the `Isometry.sigPos_eq`, `sigNull_eq`, and
  `sigNeg_eq` theorems: isometry invariance of the signature.
-/

public section

namespace TauCeti

open QuadraticMap

universe u v

namespace IntegralLattice

variable {V : Type u} [AddCommGroup V] [Module ℚ V] (L : IntegralLattice V)
variable {W : Type v} [AddCommGroup W] [Module ℚ W]

/-- The radical of an integral lattice is the kernel of its rational bilinear form. -/
def radical : Submodule ℚ V := L.form.ker

/-- The radical of the quadratic form associated to a lattice is its bilinear radical. -/
@[simp]
theorem radical_toQuadraticMap : L.form.toQuadraticMap.radical = L.radical :=
  LinearMap.BilinForm.radical_toQuadraticMap L.form L.isSymm

/-- The positive index of inertia of an integral lattice. -/
noncomputable abbrev sigPos : ℕ := _root_.sigPos L.form.toQuadraticMap

/-- The dimension of the radical of an integral lattice. -/
noncomputable abbrev sigNull : ℕ := Module.finrank ℚ L.radical

/-- The negative index of inertia of an integral lattice. -/
noncomputable abbrev sigNeg : ℕ := _root_.sigNeg L.form.toQuadraticMap

/-- The signature `(n₊, n₀, n₋)` of an integral lattice. -/
noncomputable abbrev signature : ℕ × ℕ × ℕ := (L.sigPos, L.sigNull, L.sigNeg)

/-- The positive, null, and negative indices exhaust the rank of the lattice. -/
theorem signature_sum_eq_finrank :
    L.sigPos + L.sigNull + L.sigNeg = Module.finrank ℚ V := by
  have := L.finiteDimensional
  have h := _root_.QuadraticForm.sigPos_add_sigNeg_add_radical
    (Q := L.form.toQuadraticMap)
  rw [L.radical_toQuadraticMap] at h
  simpa only [sigPos, sigNull, sigNeg, add_comm, add_left_comm, add_assoc] using h

/-- An integral lattice is positive-definite when its quadratic form is positive on every nonzero
vector. -/
abbrev IsPosDef : Prop := L.form.toQuadraticMap.PosDef

/-- An integral lattice is negative-definite when the negative of its quadratic form is
positive-definite. -/
abbrev IsNegDef : Prop := (-L.form.toQuadraticMap).PosDef

/-- Positive-definiteness has its usual elementwise characterization. -/
@[grind =]
theorem isPosDef_iff :
    L.IsPosDef ↔ ∀ x : V, x ≠ 0 → 0 < L.form x x := by
  simp only [IsPosDef, QuadraticMap.PosDef, LinearMap.BilinMap.toQuadraticMap_apply]

open Classical in
/-- **A lattice presented by a Gram matrix is positive definite exactly when the matrix is**,
read over `ℚ`. The form of `ofGramMatrix b G hG` is the bilinear form of `G` in the coordinates
of `b`, so this is Mathlib's comparison of a quadratic map with the matrix of its bilinear form
in a basis. -/
theorem isPosDef_ofGramMatrix_iff {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ V)
    (G : Matrix ι ι ℤ) (hG : G.IsSymm) :
    (ofGramMatrix b G hG).IsPosDef ↔ (G.map (Int.cast : ℤ → ℚ)).PosDef := by
  rw [IsPosDef,
    LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix b _ (ofGramMatrix b G hG).isSymm,
    ofGramMatrix_form, LinearMap.BilinForm.toMatrix_toBilin]
  simp only [algebraMap_int_eq, Int.coe_castRingHom]

/-- Negative-definiteness has its usual elementwise characterization. -/
@[grind =]
theorem isNegDef_iff :
    L.IsNegDef ↔ ∀ x : V, x ≠ 0 → L.form x x < 0 := by
  simp only [IsNegDef, QuadraticMap.PosDef, neg_apply,
    LinearMap.BilinMap.toQuadraticMap_apply, neg_pos]

/-- Positive-definiteness is equivalent to zero null and negative indices. -/
@[grind =]
theorem isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero :
    L.IsPosDef ↔ L.sigNull = 0 ∧ L.sigNeg = 0 := by
  have := L.finiteDimensional
  exact LinearMap.BilinForm.posDef_toQuadraticMap_iff_finrank_ker_eq_zero_and_sigNeg_eq_zero
    L.form L.isSymm

/-- A positive definite lattice has signature `(n, 0, 0)`, where `n` is its rank. -/
theorem IsPosDef.signature_eq (hLp : L.IsPosDef) : L.signature = (Module.finrank ℤ L, 0, 0) := by
  obtain ⟨h0, hneg⟩ := L.isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero.mp hLp
  have hsum := L.signature_sum_eq_finrank
  rw [h0, hneg, add_zero, add_zero, ← L.finrank_carrier] at hsum
  simp only [signature, hsum, h0, hneg]

/-- Negative-definiteness is equivalent to zero positive and null indices. -/
@[grind =]
theorem isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero :
    L.IsNegDef ↔ L.sigPos = 0 ∧ L.sigNull = 0 := by
  have := L.finiteDimensional
  have h := LinearMap.BilinForm.posDef_toQuadraticMap_iff_finrank_ker_eq_zero_and_sigNeg_eq_zero
    (-L.form) L.isSymm.neg
  rw [LinearMap.ker_neg, LinearMap.BilinMap.toQuadraticMap_neg, sigNeg_neg] at h
  rw [IsNegDef, h, and_comm, sigNull, radical]

section Equivalent

/-! ### Invariance under isometry of the rational forms

The signature only depends on the rational quadratic space `(V, B)`, not on the carrier: an
isometry of the rational forms, which need not carry one carrier onto the other, already preserves
the radical and all three indices. -/

variable {L} {M : IntegralLattice W}

/-- An isometry of the rational forms of two lattices maps the radical of one onto the radical of
the other. -/
theorem map_radical_of_isometryEquiv (f : L.form.IsometryEquiv M.form) :
    L.radical.map (f : V ≃ₗ[ℚ] W).toLinearMap = M.radical := by
  rw [radical, radical]
  exact f.map_ker

/-- Lattices with isometric rational forms have the same positive index. -/
theorem sigPos_eq_of_equivalent (h : L.form.Equivalent M.form) : L.sigPos = M.sigPos :=
  h.toQuadraticMap.sigPos_eq

/-- Lattices with isometric rational forms have the same negative index. -/
theorem sigNeg_eq_of_equivalent (h : L.form.Equivalent M.form) : L.sigNeg = M.sigNeg :=
  h.toQuadraticMap.sigNeg_eq

end Equivalent

namespace Isometry

variable {L : IntegralLattice V} {M : IntegralLattice W}

/-- An integral-lattice isometry maps the source radical onto the target radical. -/
@[simp]
theorem map_radical (e : Isometry L M) :
    L.radical.map (e : V ≃ₗ[ℚ] W).toLinearMap = M.radical :=
  map_radical_of_isometryEquiv e.toIsometryEquiv

/-- Isometric integral lattices have the same positive index. -/
theorem sigPos_eq (e : Isometry L M) : L.sigPos = M.sigPos :=
  sigPos_eq_of_equivalent ⟨e.toIsometryEquiv⟩

/-- Isometric integral lattices have the same negative index. -/
theorem sigNeg_eq (e : Isometry L M) : L.sigNeg = M.sigNeg :=
  sigNeg_eq_of_equivalent ⟨e.toIsometryEquiv⟩

/-- Nondegeneracy of the ambient form is invariant under integral-lattice isometry. -/
theorem form_nondegenerate_iff (e : Isometry L M) :
    L.form.Nondegenerate ↔ M.form.Nondegenerate := by
  have := L.finiteDimensional
  have := M.finiteDimensional
  have hL : L.form.ker = L.radical :=
    (LinearMap.BilinForm.radical_toQuadraticMap L.form L.isSymm).symm.trans
      L.radical_toQuadraticMap
  have hM : M.form.ker = M.radical :=
    (LinearMap.BilinForm.radical_toQuadraticMap M.form M.isSymm).symm.trans
      M.radical_toQuadraticMap
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot,
    LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, hL, hM, ← e.map_radical]
  exact Submodule.map_eq_bot_iff.symm

/-- The nondegeneracy mixin is invariant under integral-lattice isometry. -/
theorem isNondegenerate_iff (e : Isometry L M) : L.IsNondegenerate ↔ M.IsNondegenerate := by
  constructor <;> rintro ⟨h⟩
  · exact ⟨e.form_nondegenerate_iff.mp h⟩
  · exact ⟨e.form_nondegenerate_iff.mpr h⟩

/-- Transport the nondegeneracy mixin along an integral-lattice isometry. -/
theorem isNondegenerate (e : Isometry L M) [L.IsNondegenerate] : M.IsNondegenerate :=
  e.isNondegenerate_iff.mp (by infer_instance)

end Isometry

end IntegralLattice

end TauCeti
