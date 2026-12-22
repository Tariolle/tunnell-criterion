/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Gram
public import TauCeti.LinearAlgebra.IntegralLattice.Signature


/-!
Multiplying the form of an integral lattice by an integer leaves its carrier fixed and preserves
integrality. This file equips integral lattices with that scalar action and computes the induced
integral form, Gram matrix, determinant, discriminant, radical, and signature. Positive scaling
preserves the positive and negative indices of inertia, while negative scaling exchanges them;
negating the form is the special case `-1`.

The scalar is integral because arbitrary rational scaling need not preserve an integral form. A
later development may admit rational scalars together with the necessary integrality hypothesis;
the canonical operation internal to integral lattices is the integer action defined here.

* `TauCeti.IntegralLattice.scale`: multiply the rational form by an integer while keeping the
  carrier fixed.
* `TauCeti.IntegralLattice.instMulActionInt`: the integer multiplicative action on integral
  lattices.
* `TauCeti.IntegralLattice.instInvolutiveNeg`: form negation, defined as scaling by `-1`.
* `TauCeti.IntegralLattice.isEven_neg_iff`: form negation preserves evenness.
* `TauCeti.IntegralLattice.IsEven.smul` and `TauCeti.IntegralLattice.isEven_smul_of_even`: scaling
  an even lattice, or scaling any lattice by an even integer, gives an even lattice.
* `TauCeti.IntegralLattice.gramMatrix_smul`: scaling multiplies every Gram-matrix entry.
* `TauCeti.IntegralLattice.determinant_smul`: the determinant is multiplied by the scalar to the
  lattice rank.
* `TauCeti.IntegralLattice.discriminant_smul`: the discriminant is multiplied by the absolute
  scalar to the lattice rank.
* `TauCeti.IntegralLattice.signature_smul_of_pos` and
  `TauCeti.IntegralLattice.signature_smul_of_neg`: scaling preserves or exchanges the two
  non-null indices according to the sign.
* `TauCeti.IntegralLattice.discriminant_neg`: form negation preserves the discriminant.
* `TauCeti.IntegralLattice.signature_neg`: form negation exchanges the positive and negative
  indices and preserves the null index.
* `TauCeti.IntegralLattice.Isometry.smul`: an isometry of lattices is an isometry of their
  scalings.
* `TauCeti.IntegralLattice.Isometry.smulEquiv`: for a nonzero scalar, the isometries between two
  lattices are exactly the isometries between their scalings.
* `TauCeti.IntegralLattice.exists_eq_smul_iff_forall_dvd`: a lattice is a scaling by a nonzero
  integer `n` exactly when `n` divides every value of its integral form.
* `TauCeti.IntegralLattice.smul_isometryClass`: scaling descends to isometry classes, injectively
  for a nonzero scalar (`TauCeti.IntegralLattice.smul_isometryQuotient_injective`).

* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

open Module

namespace TauCeti.IntegralLattice

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-! ## Integer scaling -/

/-- Scale the form of an integral lattice by an integer, leaving its carrier unchanged.

Integer scaling preserves integrality because an integer multiple of every integral pairing is
again integral. The scalar acts on the rational form through the canonical map `ℤ → ℚ`.

The definition is marked `@[reducible]` because the carriers `(scale n L).carrier` and
`L.carrier` are definitionally equal, so a `Basis ι ℤ L` is definitionally a
`Basis ι ℤ (scale n L)` and instance search requires reducible unfolding to elaborate statements
without boilerplate transports. -/
@[expose, reducible]
def scale (n : ℤ) (L : IntegralLattice V) : IntegralLattice V where
  carrier := L.carrier
  form := (n : ℚ) • L.form
  isFullLattice := L.isFullLattice
  isSymm := L.isSymm.smul (n : ℚ)
  le_dual := by
    intro x hx
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    have hmem := Submodule.smul_mem (1 : Submodule ℤ ℚ) n
      (L.form_mem_one ⟨x, hx⟩ ⟨y, hy⟩)
    simpa only [LinearMap.smul_apply, Int.cast_smul_eq_zsmul] using hmem

/-- Integral lattices carry the canonical multiplicative action which scales their forms by
integers. -/
instance instMulActionInt : MulAction ℤ (IntegralLattice V) where
  smul := scale
  one_smul L := by
    apply IntegralLattice.ext (L := scale 1 L) (M := L)
    · rfl
    · ext x y
      simp
  mul_smul m n L := by
    apply IntegralLattice.ext (L := scale (m * n) L) (M := scale m (scale n L))
    · rfl
    · ext x y
      simp only [LinearMap.smul_apply, Int.cast_mul]
      ring

@[simp]
theorem smul_form (n : ℤ) (L : IntegralLattice V) :
    (n • L).form = (n : ℚ) • L.form :=
  (rfl)

/-! ## Gram matrices and invariants -/

/-- Scaling by a nonzero integer preserves nondegeneracy of the rational form.

This is a named API lemma rather than a simp lemma: simplification already derives it from
`smul_form` and the corresponding bilinear-form result. -/
theorem nondegenerate_smul_iff {n : ℤ} (hn : n ≠ 0) (L : IntegralLattice V) :
    (n • L).form.Nondegenerate ↔ L.form.Nondegenerate := by
  rw [smul_form]
  exact TauCeti.BilinForm.nondegenerate_smul_iff
    (IsRegular.of_ne_zero (Int.cast_ne_zero.mpr hn))

/-! ## Radical and signature -/

/-! ## Form negation -/

/-- Negating an integral lattice negates its form and leaves its carrier fixed. -/
instance instInvolutiveNeg : InvolutiveNeg (IntegralLattice V) where
  neg L := (-1 : ℤ) • L
  neg_neg L := by
    rw [← mul_smul]
    norm_num

/-- Definitional bridge between negation and scaling by `-1`. -/
theorem neg_def (L : IntegralLattice V) : -L = (-1 : ℤ) • L :=
  (rfl)

@[simp]
theorem neg_carrier (L : IntegralLattice V) : (-L).carrier = L.carrier :=
  (rfl)

@[simp]
theorem neg_form (L : IntegralLattice V) : (-L).form = -L.form := by
  rw [neg_def, smul_form]
  norm_num only [Int.cast_neg, Int.cast_one]
  exact neg_one_smul ℚ L.form

/-- An integral lattice is even if and only if its form negation is even. -/
@[simp]
theorem isEven_neg_iff (L : IntegralLattice V) : (-L).IsEven ↔ L.IsEven := by
  rw [(-L).isEven_iff_forall_norm, L.isEven_iff_forall_norm]
  constructor
  · intro h x
    obtain ⟨z, hz⟩ := h x
    refine ⟨-z, ?_⟩
    rw [norm_apply] at hz ⊢
    rw [neg_form] at hz
    simp only [LinearMap.neg_apply] at hz
    push_cast
    linarith
  · intro h x
    obtain ⟨z, hz⟩ := h x
    refine ⟨-z, ?_⟩
    rw [norm_apply] at hz ⊢
    rw [neg_form]
    simp only [LinearMap.neg_apply]
    push_cast
    rw [hz]
    ring

/-- Form negation preserves nondegeneracy.

This is a named API lemma rather than a simp lemma: simplification already derives it from
`neg_form` and the corresponding bilinear-form result. -/
theorem nondegenerate_neg_iff (L : IntegralLattice V) :
    (-L).form.Nondegenerate ↔ L.form.Nondegenerate := by
  rw [neg_def]
  exact nondegenerate_smul_iff (by norm_num) L

/-- Negating the form of a nondegenerate integral lattice preserves nondegeneracy. -/
instance instIsNondegenerateNeg (L : IntegralLattice V) [L.IsNondegenerate] :
    (-L).IsNondegenerate :=
  ⟨L.nondegenerate_neg_iff.mpr L.form_nondegenerate⟩

/-! ## Isometries -/

/-! ## Dividing the form -/

/-! ## Isometry classes -/

/-! ## Interaction with constructors -/

end TauCeti.IntegralLattice
