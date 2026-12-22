/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.Maps
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.TensorProduct.Tower


/-!
Let `R → S → T` be a tower of commutative semirings, `U` a commutative `R`-algebra and
`u : U →ₐ[R] T` an `R`-algebra map. The `S`-algebra map `S ⊗[R] U → T`, `x ⊗ y ↦ x * u y`, is
bijective as soon as `u` carries a basis of `U` over `R` to a basis of `T` over `S`: it carries the
basis `1 ⊗ bᵢ` of `S ⊗[R] U` over `S` (Mathlib's `Algebra.TensorProduct.basis`) to that basis of
`T`.

The coordinates in these bases are natural in the algebra: for `φ : A →ₐ[R] A'`, the coordinates
of `(φ ⊗ id) x` in the basis `1 ⊗ bᵢ` of `A' ⊗[R] M` are `φ` applied to those of `x`.

When `includeLeft : B →ₐ[R] B ⊗[R] K` is injective for a division semiring `K`, rescaling a
`B`-basis `b` of a `B`-module `M` by any family of nonzero scalars `c j : K` yields a `B`-linearly
independent family `b j ⊗ₜ[R] c j` in `M ⊗[R] K`.

* `Algebra.TensorProduct.lift_bijective_of_basis`: the lift `S ⊗[R] U → T` of `S → T` and `u` is
  bijective if `u` carries a basis of `U` over `R` to a basis of `T` over `S`.
* `Algebra.TensorProduct.basis_repr_rTensor`: the coordinates of `(φ ⊗ id) x` are `φ` applied to
  the coordinates of `x`.
* `Algebra.TensorProduct.linearIndependent_basis_tmul`: rescaling a `B`-basis `b` of `M` by
  nonzero scalars `c j : K` preserves `B`-linear independence in `M ⊗[R] K` when
  `includeLeft : B →ₐ[R] B ⊗[R] K` is injective.
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

/-- The coordinates of `(φ ⊗ id) x` in the basis `1 ⊗ bᵢ` of `A' ⊗[R] M` are `φ` applied to the
coordinates of `x` in the basis `1 ⊗ bᵢ` of `A ⊗[R] M`. -/
@[simp]
theorem basis_repr_rTensor {R A A' M ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Semiring A'] [Algebra R A'] [AddCommMonoid M] [Module R M] (b : Module.Basis ι R M)
    (φ : A →ₐ[R] A') (x : A ⊗[R] M) (i : ι) :
    (basis A' b).repr (φ.toLinearMap.rTensor M x) i = φ ((basis A b).repr x i) := by
  induction x using _root_.TensorProduct.inductionOn with
  | tmul a m => simp
  | add x y hx hy => simp_all

end Algebra.TensorProduct
