/-
Copyright (c) 2020 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Johan Commelin

Backported from Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 (used by TauCeti 0ebf08ec).
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Basic
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Lifting linear maps from base-changed modules

This file defines the lift of an `R`-linear map from `M` to an `A`-module `N` to an `A`-linear
map from `A ⊗[R] M` to `N`.
-/

@[expose] public section

open scoped TensorProduct

open TensorProduct

namespace LinearMap

variable {R M N} (A) [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid M]
variable [AddCommMonoid N] [Module R M] [Module R N] [Module A N] [IsScalarTower R A N]






lemma comp_liftBaseChange {P} [AddCommMonoid P] [Module A P] [Module R P] [IsScalarTower R A P]
    (l : M →ₗ[R] N) (l' : N →ₗ[A] P) :
      l' ∘ₗ l.liftBaseChange A = (l'.restrictScalars R ∘ₗ l).liftBaseChange A := by
  ext
  simp



end LinearMap
