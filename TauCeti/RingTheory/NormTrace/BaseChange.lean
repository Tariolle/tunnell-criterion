/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
import TauCeti.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.TensorProduct.Free
import TauCeti.LinearAlgebra.Trace.RestrictScalars
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic


/-!
This file records the compatibility of algebra norms and traces with scalar extension.
The multiplication-matrix identity holds over semirings; the norm identities also allow
noncommutative algebras.

* `TauCeti.Algebra.norm_baseChange_tmul`, `TauCeti.Algebra.trace_baseChange_tmul`, and
  `TauCeti.Algebra.trace_tmul`: the norm and trace of pure tensors in `A ⊗[K] B` over `A` are
  computed from those in `B` over `K`.
* `TauCeti.Algebra.trace_tmul_mul_smul` and `TauCeti.Algebra.sum_trace_mul_smul_tmul_eq`:
  trace-pairing scalar multiplication and trace-dual expansions pass from `B / K` to the scalar
  extension `A ⊗[K] B / A`.
* `TauCeti.Algebra.leftMulMatrix_rTensor`, `TauCeti.Algebra.norm_rTensor`: the matrix of
  multiplication on `P ⊗[K] B` (for a finite `K`-basis of `B`) and the norm of `P ⊗[K] B` over `P`
  (for a free `K`-algebra `B`, finite or not) are compatible with every `K`-algebra map
  `φ : P →ₐ[K] T`. When `B` has a finite `K`-basis, taking `P` to be a polynomial ring and `φ` an
  evaluation map shows that the norm on every base change `T ⊗[K] B` is a specialization of the
  generic norm form.
* `TauCeti.Algebra.norm_sum_X_tmul_tensorProductBasis`: the generic norm form of `T ⊗[K] B` over
  `T` is the image of that of `B` over `K`.
* `Module.Basis.norm_sum_tmul_eq_aeval`: the norm of `∑ j, xⱼ ⊗ bⱼ` over `T` is the generic norm
  form of `B` evaluated at `x`.
* `Module.Basis.norm_baseChange_equivFun_symm` gives the norm in scalar-extended basis
  coordinates as a determinant, and `Module.Basis.norm_baseChange_equivFun_symm_smul` gives its
  homogeneity. For the coordinates of the unit or of a product, `LinearEquiv.symm_apply_apply`
  reduces the norm computation to `map_one` or `map_mul` for `Algebra.norm`.
* `Module.Basis.one_le_abs_norm_baseChange_intCast` bounds the absolute norm of a nonzero
  integer coordinate vector in a rational division algebra with integral structure constants.
* `TauCeti.Algebra.charpoly_lmul_eq_norm`: for a finite free `K`-algebra `B`, the characteristic
  polynomial of multiplication by `x ∈ T ⊗[K] B` over `T` is the norm of `X - x` over `T[X]`.
* `TauCeti.Algebra.trace_baseChange_tmul_of_isScalarTower`: for a tower `R → S → T` and an
  `R`-algebra `C` with `S ⊗[R] C` free over `S`, the trace of `1 ⊗ c` in `T ⊗[R] C` is the
  image of its trace in `S ⊗[R] C`.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u

section Semiring

variable {K : Type u} [CommSemiring K] {B : Type*} [Semiring B] [Algebra K B]

section LeftMulMatrix

variable {P T : Type*} [CommSemiring P] [Algebra K P] [CommSemiring T] [Algebra K T]

/-- The matrix of multiplication on `P ⊗[K] B`, in the basis induced by a basis of `B`, maps
entrywise along a `K`-algebra map `φ : P →ₐ[K] T` to that of the corresponding element of
`T ⊗[K] B`. -/
theorem Algebra.leftMulMatrix_rTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K B) (φ : P →ₐ[K] T) (x : P ⊗[K] B) :
    Algebra.leftMulMatrix (Algebra.TensorProduct.basis T b)
        (Algebra.TensorProduct.rTensor B φ x) =
      φ.mapMatrix (Algebra.leftMulMatrix (Algebra.TensorProduct.basis P b) x) := by
  ext i j
  have hj : Algebra.TensorProduct.rTensor B φ (Algebra.TensorProduct.basis P b j) =
      Algebra.TensorProduct.basis T b j := by simp
  rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul, ← hj, ← map_mul]
  exact Algebra.TensorProduct.basis_repr_rTensor b φ _ i

end LeftMulMatrix

variable [Module.Free K B]
variable {P T : Type*} [CommRing P] [Algebra K P] [CommRing T] [Algebra K T]

/-- The norm of `P ⊗[K] B` over `P` commutes with base change along a `K`-algebra map
`φ : P →ₐ[K] T`. When `B` is not finite over `K` both norms are `1`. -/
theorem Algebra.norm_rTensor (φ : P →ₐ[K] T) (x : P ⊗[K] B) :
    Algebra.norm T (Algebra.TensorProduct.rTensor B φ x) = φ (Algebra.norm P x) := by
  classical
  by_cases hfin : Module.Finite K B
  · let b := Module.Free.chooseBasis K B
    rw [Algebra.norm_eq_matrix_det (Algebra.TensorProduct.basis T b),
      Algebra.norm_eq_matrix_det (Algebra.TensorProduct.basis P b),
      Algebra.leftMulMatrix_rTensor]
    exact (φ.toRingHom.map_det _).symm
  · nontriviality T
    have : Nontrivial P := φ.toRingHom.domain_nontrivial
    rw [Algebra.norm_eq_one_of_not_module_finite (mt Module.Finite.of_baseChange hfin),
      Algebra.norm_eq_one_of_not_module_finite (mt Module.Finite.of_baseChange hfin), map_one]

variable [Module.Finite K B]

end Semiring

variable {K : Type u} [CommRing K]
variable {A B : Type*} [CommRing A] [Algebra K A]

section Norm

variable [Ring B] [Algebra K B]
variable [Module.Free K B]

/-- Norm commutes with scalar extension on a pure tensor. When `B` is not finite over `K` both
norms are `1`. -/
@[simp]
theorem Algebra.norm_baseChange_tmul (x : B) :
    Algebra.norm A ((1 : A) ⊗ₜ[K] x) = algebraMap K A (Algebra.norm K x) := by
  simpa [← Algebra.norm_eq_of_algEquiv (Algebra.TensorProduct.lid K B) ((1 : K) ⊗ₜ[K] x)] using
    Algebra.norm_rTensor (Algebra.ofId K A) ((1 : K) ⊗ₜ[K] x)

end Norm

section BasisCoordinates

variable {R S B : Type*} [CommSemiring R] [CommRing S] [Semiring B] [Algebra R S] [Algebra R B]
variable {ι : Type*} [Fintype ι]

end BasisCoordinates

section GenericNorm

variable [Ring B] [Algebra K B]
variable {T : Type*} [CommRing T] [Algebra K T]

end GenericNorm

section Trace

variable [CommRing B] [Algebra K B]
variable [Module.Free K B]

/-- Trace commutes with scalar extension on a pure tensor. When `B` is not finite over `K` both
traces are `0`. -/
@[simp]
theorem Algebra.trace_baseChange_tmul (x : B) :
    Algebra.trace A (TensorProduct K A B) ((1 : A) ⊗ₜ[K] x) =
      algebraMap K A (Algebra.trace K B x) := by
  by_cases hfin : Module.Finite K B
  · simp only [Algebra.trace_apply, ← Algebra.baseChange_lmul, LinearMap.trace_baseChange]
  · nontriviality A
    rw [Algebra.trace_eq_zero_of_not_finite hfin,
      Algebra.trace_eq_zero_of_not_finite (mt Module.Finite.of_baseChange hfin)]
    simp

end Trace

section TraceTower

variable {R S T C : Type*} [CommSemiring R] [CommRing S] [CommRing T] [CommSemiring C]
  [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [Algebra R C]
  [Module.Free S (S ⊗[R] C)]

end TraceTower

end TauCeti
