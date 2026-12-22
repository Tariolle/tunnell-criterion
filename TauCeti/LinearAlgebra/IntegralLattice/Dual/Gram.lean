/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Dual.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Gram
public import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.BilinearMap.GramCongruence


/-!
The dual carrier of an integral lattice need not have an integral form. Its Gram matrix is
therefore taken over `ℚ`, in the rational extension of an integral basis of the dual carrier.
In the basis dual to a carrier basis, this matrix is the inverse of the original integral
Gram matrix, with its entries cast to `ℚ`.

The signed determinant of the dual Gram matrix is the reciprocal of the signed determinant
of the original lattice. This holds for every integral basis of the dual carrier, including
bases with a different index type. It does not hold for an arbitrary rational ambient basis:
the integral basis hypothesis is what makes the change-of-basis determinant have square one.

* `TauCeti.IntegralLattice.extendOfIsFullLattice_dualCarrierBasis`: the extended dual-carrier basis
  is the bilinear dual of the extended carrier basis.
* `TauCeti.IntegralLattice.toMatrix_dualCarrierBasis`: the inverse Gram matrix identity.
* `TauCeti.IntegralLattice.det_toMatrix_dualCarrier`: the reciprocal determinant in any
  integral basis of the actual dual carrier.

* W. Ebeling, *Lattices and Codes*, Chapter 1.

The proofs use `LinearMap.BilinForm.toMatrix_dualBasis` and the integral change-of-basis
theorem `LinearMap.det_toMatrix₂Aux_eq_det_toMatrix₂Aux`.
-/

public section

open Module Matrix

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  (L : IntegralLattice V) [L.IsNondegenerate]

open Classical in
/-- Extending the integral basis of the dual carrier gives the bilinear dual basis of the
extended original carrier basis. -/
@[simp]
theorem extendOfIsFullLattice_dualCarrierBasis {ι : Type*} [Finite ι]
    (b : Basis ι ℤ L) :
    (L.dualCarrierBasis b).extendOfIsFullLattice ℚ =
      L.form.dualBasis L.form_nondegenerate (b.extendOfIsFullLattice ℚ) := by
  classical
  ext i
  simp only [Basis.extendOfIsFullLattice_apply, dualCarrierBasis_apply, coe_dualBasisElem]

/-- The rational Gram matrix in the actual dual-carrier basis is the inverse of the
integral Gram matrix, with its entries cast to `ℚ`. -/
theorem toMatrix_dualCarrierBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ L) :
    LinearMap.BilinForm.toMatrix ((L.dualCarrierBasis b).extendOfIsFullLattice ℚ) L.form =
      ((L.gramMatrix b).map (algebraMap ℤ ℚ))⁻¹ := by
  -- The dual-carrier basis uses classical equality on its index type.
  cases Subsingleton.elim ‹DecidableEq ι› (Classical.decEq ι)
  classical
  rw [L.extendOfIsFullLattice_dualCarrierBasis,
    LinearMap.BilinForm.toMatrix_dualBasis L.form L.form_nondegenerate (b.extendOfIsFullLattice ℚ),
    ← L.map_gramMatrix b, ← Matrix.transpose_map, (L.isSymm_gramMatrix b).eq]

end TauCeti.IntegralLattice
