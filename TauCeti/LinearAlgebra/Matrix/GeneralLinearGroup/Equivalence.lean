/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
Matrices related by `L * A * R` with `L` and `R` invertible. Rows and columns are transformed
independently, so the two index types are separate, and nothing here needs more than a
semiring.

* `Matrix.GeneralLinearGroup.inv_mul_mul_inv_eq_iff_mul_mul_eq`: inverting a two-sided
  invertible transformation.
* `Equiv.reindexGL`: reindexing the rows and columns of a general linear group along an
  equivalence of index types, with identity, inverse, and composition laws, membership in the
  image of a subgroup (`Equiv.mem_map_reindexGL_iff`), and invariance of the determinant over a
  commutative ring.
-/

namespace Matrix.GeneralLinearGroup

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

public section

end

end Matrix.GeneralLinearGroup

namespace Equiv

public section

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  (e : n ≃ p) (R : Type*) [Semiring R]

/-- Reindexing along an equivalence of index types, as a group isomorphism of general linear
groups. -/
def reindexGL : GL n R ≃* GL p R :=
  Units.mapEquiv (Matrix.reindexRingEquiv R e).toMulEquiv

@[simp]
theorem coe_reindexGL (M : GL n R) :
    (reindexGL e R M : Matrix p p R) = (M : Matrix n n R).submatrix e.symm e.symm :=
  (rfl)

/-- Reindexing along the identity equivalence is the identity. -/
@[simp]
theorem reindexGL_refl : (Equiv.refl n).reindexGL R = MulEquiv.refl (GL n R) :=
  (rfl)

/-- The inverse of reindexing is reindexing along the inverse equivalence. -/
@[simp]
theorem reindexGL_symm : (e.reindexGL R).symm = e.symm.reindexGL R :=
  (rfl)

/-- Successive reindexings compose according to the equivalences of index types. -/
@[simp]
theorem reindexGL_trans_reindexGL {q : Type*} [Fintype q] [DecidableEq q] (e' : p ≃ q) :
    (e.reindexGL R).trans (e'.reindexGL R) = (e.trans e').reindexGL R :=
  (rfl)

/-- Reindexing back after reindexing recovers the original invertible matrix. -/
@[simp]
theorem reindexGL_symm_apply_reindexGL (M : GL n R) :
    e.symm.reindexGL R (e.reindexGL R M) = M := by
  rw [← reindexGL_symm, MulEquiv.symm_apply_apply]

/-- Reindexing after reindexing back recovers the original invertible matrix. -/
@[simp]
theorem reindexGL_apply_symm_reindexGL (M : GL p R) :
    e.reindexGL R (e.symm.reindexGL R M) = M := by
  rw [← reindexGL_symm, MulEquiv.apply_symm_apply]

/-- Over a commutative ring, reindexing does not change the determinant. -/
@[simp]
theorem det_reindexGL {S : Type*} [CommRing S] (M : GL n S) :
    Matrix.GeneralLinearGroup.det (e.reindexGL S M) = Matrix.GeneralLinearGroup.det M :=
  Units.ext (by simp [Matrix.GeneralLinearGroup.val_det_apply])

end

end Equiv
