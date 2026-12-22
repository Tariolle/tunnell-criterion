/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Dual.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Norm
import Mathlib.Algebra.BigOperators.Field
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Order.Fin.Basic


/-!
An integral symmetric matrix `G` indexed by a finite type `ι` presents an integral lattice on
`ι → ℚ`, namely `ofGramMatrix (Pi.basisFun ℚ ι) G hG`, whose carrier is the standard integral
lattice `ι → ℤ`
and whose form is `⟨x, y⟩ = ∑ᵢⱼ xᵢ Gᵢⱼ yⱼ`.  This is how a Cartan matrix presents a root lattice,
the standard coordinate vectors playing the role of the simple roots.

This file expands the form, the carrier and the dual carrier of such a lattice in coordinates.  The
dual carrier is described by the row combinations of `G`: a vector is dual-integral exactly when
`G *ᵥ x` is an integer vector, which is what makes the discriminant group of a lattice given by a
Cartan matrix computable from that matrix alone.

* `TauCeti.IntegralLattice.form_ofGramMatrix_basisFun_apply`: the form in coordinates.
* `TauCeti.IntegralLattice.norm_ofGramMatrix_basisFun_intCast`: the rational norm of an integer
  vector is its integral Gram-matrix norm.
* `TauCeti.IntegralLattice.form_ofGramMatrix_basisFun_intCast`: the rational form of two integer
  vectors is their integral Gram-matrix form.
* `TauCeti.IntegralLattice.ofGramMatrixBasisFunEquiv`: the identification of `ι → ℤ` with the
  lattice.
* `TauCeti.IntegralLattice.form_ofGramMatrix_basisFun_right`: pairing against a standard
  coordinate vector is the corresponding row combination of `G`.
* `TauCeti.IntegralLattice.form_ofGramMatrix_basisFun_basisFun`: the Gram matrix of the standard
  coordinate basis is `G`.
* `TauCeti.IntegralLattice.mem_ofGramMatrix_basisFun_carrier_iff`: the carrier is `ℤⁿ`.
* `TauCeti.IntegralLattice.eq_ofGramMatrix_basisFun`: a lattice with carrier `ℤⁿ` whose form pairs
  the standard coordinate vectors by `G` is the lattice presented by `G`.
* `TauCeti.IntegralLattice.mem_ofGramMatrix_basisFun_dualCarrier_iff`: the dual carrier consists of
  the vectors whose row combinations against `G` are integers.
* `TauCeti.IntegralLattice.form_ofGramMatrix_basisFun_of_sum_eq_ite` and
  `TauCeti.IntegralLattice.mem_ofGramMatrix_basisFun_dualCarrier_of_sum_eq_ite`: if the row
  combinations of `G` against a rational vector `x` are `δ_{i, i₀}`, then `y` pairs with `x` to
  `y i₀` for every `y`, and `x` is dual-integral. The hypothesis holds for `x = c / d` when
  `G c = d • e_{i₀}` over `ℤ` (`Matrix.sum_mul_div_eq_ite`).
* `TauCeti.IntegralLattice.apply_eq_sum_mul_form_ofGramMatrix_basisFun_div` and
  `TauCeti.IntegralLattice.intCast_mul_form_ofGramMatrix_basisFun_self`: if `G M = d • 1` over
  `ℤ`, a vector is recovered from its pairings `w` with the coordinate vectors as `M w / d`, and
  `d` times its norm is the value of the integral quadratic form `M` on `w`. For a Cartan matrix
  this computes in the weight lattice with an integral multiple of the inverse Cartan matrix.
* `TauCeti.IntegralLattice.mem_ofGramMatrix_basisFun_dualCarrier_of_mul_eq_smul_one` and
  `TauCeti.IntegralLattice.form_ofGramMatrix_basisFun_of_mul_eq_smul_one`: if `G M = d • 1` over
  `ℤ` with `d ≠ 0`, the columns of `M / d` are the dual basis vectors.
-/

public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ) (c : ι → ℤ) (d : ℤ)
  (hd : d ≠ 0) (i₀ : ι)
include hd

end Matrix

namespace TauCeti

namespace IntegralLattice

open Finset

section StandardCoordinates

variable {ι : Type*} [Fintype ι] (G : Matrix ι ι ℤ) (hG : G.IsSymm)

/-- The form of the lattice presented by `G` on `ι → ℚ`, expanded in coordinates. -/
theorem form_ofGramMatrix_basisFun_apply (x y : ι → ℚ) :
    (ofGramMatrix (Pi.basisFun ℚ ι) G hG).form x y =
      ∑ i, x i * ∑ j, ((G i j : ℤ) : ℚ) * y j := by
  -- `ofGramMatrix` and its `form` lemma are stated with classical decidability, so the
  -- `Matrix.toBilin` rewrite has to elaborate against the same instance.
  let _ : DecidableEq ι := Classical.decEq _
  rw [ofGramMatrix_form, Matrix.toBilin_apply]
  simp only [Pi.basisFun_repr, Matrix.map_apply, algebraMap_int_eq, eq_intCast]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _)

open _root_.Matrix in
/-- The rational norm of an integer vector in a standard-coordinate Gram-matrix lattice is its
integral Gram-matrix norm. -/
theorem norm_ofGramMatrix_basisFun_intCast (v : ι → ℤ) :
    (ofGramMatrix (Pi.basisFun ℚ ι) G hG).norm (fun j ↦ (v j : ℚ)) =
      (((v ᵥ* G) ⬝ᵥ v : ℤ) : ℚ) := by
  rw [norm_apply, form_ofGramMatrix_basisFun_apply]
  simp only [vecMul, dotProduct]
  push_cast
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The identification of the integer coordinate vectors with a standard-coordinate Gram-matrix
lattice, given by the coordinates in its canonical carrier basis. -/
noncomputable def ofGramMatrixBasisFunEquiv :
    (ι → ℤ) ≃ₗ[ℤ] ofGramMatrix (Pi.basisFun ℚ ι) G hG :=
  (ofGramMatrix.basis (Pi.basisFun ℚ ι) G hG).equivFun.symm

/-- An integer coordinate vector, viewed in the lattice, is its rational cast. -/
@[simp]
theorem coe_ofGramMatrixBasisFunEquiv_apply (v : ι → ℤ) :
    (ofGramMatrixBasisFunEquiv G hG v : ι → ℚ) = fun j ↦ (v j : ℚ) := by
  classical
  funext j
  simp [ofGramMatrixBasisFunEquiv, Module.Basis.equivFun_symm_apply, Pi.single_apply]

section Weight

variable [DecidableEq ι] (x : ι → ℚ) (i₀ : ι)
  (hx : ∀ i, ∑ j, ((G i j : ℤ) : ℚ) * x j = if i = i₀ then 1 else 0)
include hx

end Weight

section Inverse

variable [DecidableEq ι] {M : Matrix ι ι ℤ} {d : ℤ} (hM : G * M = d • 1)
include hM

end Inverse

end StandardCoordinates

end IntegralLattice

end TauCeti
