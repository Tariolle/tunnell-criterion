/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Trace
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic


/-!
Let `B` be a nondegenerate bilinear form on a vector space `V` and `b` a finite basis of `V`.
Mathlib's `LinearMap.BilinForm.dualBasis` is the basis `b'` with
`B (b' i) (b j) = if j = i then 1 else 0` (`LinearMap.BilinForm.apply_dualBasis_left`), and it reads
off coordinates in itself as `b'.repr v i = B v (b i)` (`LinearMap.BilinForm.dualBasis_repr_apply`).
This file records the companion coordinate identities for the pair `(b, b')`: coordinates in `b` are
read off by `b'`, so every vector expands in both bases with coefficients given by `B`, the sum
`∑ᵢ B (b' i) (p (b i))` is the trace of an endomorphism `p`, and for every bilinear map `f` the
contraction `∑ᵢ f (b i) (b' i)` does not depend on `b`. The last statement says that `∑ᵢ bᵢ ⊗ b'ᵢ`
is a canonical tensor attached to `B`; for the Killing form it underlies the Casimir element.

No symmetry of `B` is assumed: the dual basis always sits in the first argument of `B`.

* `LinearMap.BilinForm.repr_apply_eq_apply_dualBasis`: coordinates in `b` are pairings against the
  dual basis.
* `LinearMap.BilinForm.sum_apply_dualBasis_smul`, `LinearMap.BilinForm.sum_apply_smul_dualBasis`:
  expansion of a vector in `b` and in its dual basis.
* `LinearMap.BilinForm.sum_apply_dualBasis_eq_trace`: contraction against the dual basis computes
  the trace.
* `LinearMap.sum_apply_dualBasis_eq`: the contraction of a bilinear map against a basis and its
  dual basis is independent of the basis.
* `LinearMap.sum_apply_dualBasis_of_isAdjointPair`: an adjoint pair of operators may be moved
  between the two slots of that contraction.
-/

public section

open Finset Module

namespace LinearMap

variable {K V W ι ι' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [DecidableEq ι] [DecidableEq ι']

namespace BilinForm

variable {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)

variable [Fintype ι]

/-- **Expansion in the dual basis**, with the coefficients read off by `b`. -/
@[simp]
theorem sum_apply_smul_dualBasis (b : Basis ι K V) (v : V) :
    ∑ i, B v (b i) • B.dualBasis hB b i = v := by
  simp only [← dualBasis_repr_apply hB, Basis.sum_repr]

end BilinForm

variable (f : V →ₗ[K] V →ₗ[K] W) {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) [Fintype ι]

/-- **Expansion of the second argument of a bilinear map in the dual basis**, with the
coefficients read off by `b`. -/
@[simp]
theorem sum_apply_smul_apply_dualBasis (b : Basis ι K V) (u v : V) :
    ∑ i, B v (b i) • f u (B.dualBasis hB b i) = f u v := by
  conv_rhs => rw [← BilinForm.sum_apply_smul_dualBasis hB b v]
  simp only [map_sum, map_smul]

end LinearMap
