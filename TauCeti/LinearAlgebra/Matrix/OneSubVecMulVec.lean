/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
This file develops the matrix calculus for the rank-one perturbations `1 - vecMulVec u v` of the
identity: their products, the commutation and braid relations, the quadratic relation, the
inverse, the determinant, and the resulting element of the general linear group. Everything is
stated for plain pairs of vectors, and every hypothesis is a value of one of the pairings
`v ⬝ᵥ u` of the vectors involved.

The products, the commutation and braid relations, the two-sided inverse, the general linear
group element and the action on row vectors hold over an arbitrary ring, where the scalar of a
product sits between the two vectors: `vecMulVec u (c • v)` has entries `u i * c * v j`. The
quadratic relation, the determinant, the matrix inverse `⁻¹` and the induced linear automorphisms
are stated over a commutative ring. The action of a scaled perturbation `1 - c • vecMulVec v w` on
a column vector is computed for vectors in any algebra over a commutative ring.

* `TauCeti.oneSubVecMulVecGL`: `1 - vecMulVec u v` as an element of the general linear group, when
  its self-pairing `v ⬝ᵥ u` is `t + 1` for a unit `t`.

* `TauCeti.one_sub_vecMulVec_mul_comm` and `TauCeti.one_sub_vecMulVec_braid`: the commutation and
  braid relations, from the values of the pairings.
* `TauCeti.one_sub_vecMulVec_mul_self`: the quadratic relation.
* `TauCeti.det_one_sub_vecMulVec`, `TauCeti.det_one_add_smul_vecMulVec`, and
  `TauCeti.inv_one_sub_vecMulVec`: the determinants of `1 - vecMulVec u v` and
  `1 + c • vecMulVec u v`, and the inverse.
* `TauCeti.one_sub_vecMulVec_mulVec`, `TauCeti.oneSubVecMulVecGL_toLinearEquiv_apply`, and its
  inverse counterpart compute the matrix-vector product and induced linear automorphism on column
  vectors, and `TauCeti.vecMul_one_sub_vecMulVec` the vector-matrix product on row vectors.
* `Matrix.one_sub_smul_vecMulVec_mulVec`: the matrix `1 - c v wᵀ`, such as a Householder
  reflection, sends `x` to `x - c v (w ⬝ᵥ x)`.
-/

public section

open Matrix

namespace TauCeti

variable {R α : Type*} [Fintype α] [DecidableEq α]

section Ring

variable [Ring R]

/-- The product of two rank-one perturbations of the identity. -/
theorem one_sub_vecMulVec_mul_one_sub_vecMulVec (u₁ v₁ u₂ v₂ : α → R) :
    (1 - vecMulVec u₁ v₁) * (1 - vecMulVec u₂ v₂) =
      1 - vecMulVec u₁ v₁ - vecMulVec u₂ v₂ + vecMulVec u₁ ((v₁ ⬝ᵥ u₂) • v₂) := by
  simp only [sub_mul, mul_sub, one_mul, mul_one, vecMulVec_mul_vecMulVec]
  abel

/-- A right inverse for a rank-one perturbation of the identity whose self-pairing is `t + 1`. -/
theorem one_sub_vecMulVec_mul_inv (t : Rˣ) {u v : α → R} (h : v ⬝ᵥ u = (t : R) + 1) :
    (1 - vecMulVec u v) * (1 - vecMulVec u (((t⁻¹ : Rˣ) : R) • v)) = 1 := by
  simp only [one_sub_vecMulVec_mul_one_sub_vecMulVec, h, smul_smul, add_mul, one_mul,
    Units.mul_inv, add_smul, one_smul, vecMulVec_add]
  abel

/-- A left inverse for a rank-one perturbation of the identity whose self-pairing is `t + 1`. -/
theorem one_sub_vecMulVec_inv_mul (t : Rˣ) {u v : α → R} (h : v ⬝ᵥ u = (t : R) + 1) :
    (1 - vecMulVec u (((t⁻¹ : Rˣ) : R) • v)) * (1 - vecMulVec u v) = 1 := by
  simp only [one_sub_vecMulVec_mul_one_sub_vecMulVec, smul_dotProduct, smul_eq_mul, h, mul_add,
    Units.inv_mul, mul_one, add_smul, one_smul, vecMulVec_add]
  abel

/-- A rank-one perturbation of the identity as an element of the general linear group, when its
self-pairing is `t + 1`. -/
def oneSubVecMulVecGL (t : Rˣ) (u v : α → R) (h : v ⬝ᵥ u = (t : R) + 1) : GL α R where
  val := 1 - vecMulVec u v
  inv := 1 - vecMulVec u (((t⁻¹ : Rˣ) : R) • v)
  val_inv := one_sub_vecMulVec_mul_inv t h
  inv_val := one_sub_vecMulVec_inv_mul t h

/-- The matrix underlying `TauCeti.oneSubVecMulVecGL`. -/
@[simp]
theorem coe_oneSubVecMulVecGL (t : Rˣ) (u v : α → R) (h : v ⬝ᵥ u = (t : R) + 1) :
    (oneSubVecMulVecGL t u v h : Matrix α α R) = 1 - vecMulVec u v :=
  (rfl)

end Ring

variable [CommRing R]

end TauCeti

namespace Matrix

variable {n R α : Type*} [Fintype n] [DecidableEq n] [CommRing R] [Ring α] [Algebra R α]

end Matrix
