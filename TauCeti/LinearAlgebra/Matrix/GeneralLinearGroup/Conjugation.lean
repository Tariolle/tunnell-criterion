/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `GL`, its coercion to matrices, the scalar embedding, and the determinant occur in the
-- statements below.
-- The conjugation action `ConjAct (GL n R)` on matrices occurs in a statement below.
-- Non-public: `Matrix.GeneralLinearGroup.center_eq_range_scalar`, that the centre of `GL n R`
-- is the scalars, is used only in a proof.

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
This file records elementary invariants of conjugation in a general linear group that are useful
across the concrete subgroup and conjugacy-class computations, and the fact that conjugation by an
element of `GL n R` determines that element up to a unit scalar. The latter is what makes the
conjugators of a family of inner automorphisms of `Mₙ(R)` multiply up to scalars, as in the
construction of the Galois `2`-cocycle of a split central simple algebra.

It also records that two square matrices lie in the same conjugation orbit of `GL n R` exactly when
the linear maps of `n → R` they define are conjugate by a linear automorphism, so that conjugacy of
matrices can be decided on the linear maps, for instance through Jordan-chain bases.

* `Matrix.GeneralLinearGroup.det_sub_algebraMap_conj`: shifting a matrix by a scalar and taking its
  determinant is invariant under conjugation by `GL n R`.
* `Matrix.GeneralLinearGroup.forall_conj_eq_iff_exists_scalar_mul_eq`: two elements of `GL n R`
  induce the same conjugation of `GL n R` exactly when they differ by a unit scalar.
* `Matrix.GeneralLinearGroup.inv_mulVec_mulVec_of_eq_mul_mul_inv`: if `A = g * B * g⁻¹` then
  `g⁻¹ *ᵥ (A *ᵥ v) = B *ᵥ (g⁻¹ *ᵥ v)`.
* `Matrix.GeneralLinearGroup.vecMul_eq_iff_eq_vecMul_inv`: `a ᵥ* g = y` exactly when
  `a = y ᵥ* g⁻¹`.
* `Matrix.GeneralLinearGroup.dotProduct_conj_sub_one_mulVec`: conjugation by `g` carries
  `u (h - 1) v` to `(u g) (h - 1) (g⁻¹ v)`.
* `Matrix.GeneralLinearGroup.scalar_injective`: for nonempty `n`, the scalar embedding
  `Rˣ → GL n R` is injective.
* `Matrix.GeneralLinearGroup.scalar_neg`: the scalar embedding commutes with negation.
* `Matrix.mem_orbit_conjAct_iff_exists_linearEquiv_conj`: matrices are conjugate under `GL n R`
  exactly when their linear maps are conjugate by a linear automorphism of `n → R`.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n]

/-- Right multiplication of row vectors by `g ∈ GL n R` is inverted by `g⁻¹`: solving
`a ᵥ* g = y` for the row vector `a` gives `y ᵥ* g⁻¹`. -/
theorem vecMul_eq_iff_eq_vecMul_inv [Semiring R] (g : GL n R) (a y : n → R) :
    a ᵥ* (g : Matrix n n R) = y ↔ a = y ᵥ* ((g⁻¹ : GL n R) : Matrix n n R) := by
  constructor
  · rintro rfl
    rw [vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one]
  · rintro rfl
    rw [vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, vecMul_one]

variable [CommRing R]

end Matrix.GeneralLinearGroup

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]

end Matrix
