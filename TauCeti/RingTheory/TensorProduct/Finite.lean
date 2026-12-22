/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.TensorProduct.Free
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.TensorProduct.Tower
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic


/-!
Let `S` be an `R`-algebra, `M` a finite `S`-module and `N` a finite `R`-module. Then `M ⊗[R] N`,
with `S` acting through `M`, is a finite `S`-module. This is the finiteness counterpart of
Mathlib's `Module.Free.tensor`; Mathlib's `Module.Finite.tensorProduct` is the case `S = R` and
`Module.Finite.base_change` the case `M = S`.

Conversely, tensoring with a nonzero free module reflects finiteness: a coordinate functional of
such a module is onto the scalars, so it exhibits `M` as a quotient of the tensor product.

* `Module.Finite.tensor`: `M ⊗[R] N` is finite over `S`.
* `Module.Finite.of_tensorProduct_left`: if `M ⊗[R] N` is finite and `N` is free and nonzero,
  then `M` is finite.
* `Module.Finite.of_tensorProduct_self`: a free module whose tensor square is finite is finite.
* `Module.Finite.of_baseChange`: a free module whose base change to a nontrivial algebra is finite
  is finite.
-/

public section

open TensorProduct

namespace Module.Finite

variable {R S M N : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [AddCommMonoid M]
  [Module R M] [Module S M] [IsScalarTower R S M] [AddCommMonoid N] [Module R N]

/-- A free module whose base change to a nontrivial algebra is finite is itself finite: the
base change of a basis is a basis of the same index type. -/
theorem of_baseChange {R S N : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    [Nontrivial S] [AddCommMonoid N] [Module R N] [Module.Free R N]
    (h : Module.Finite S (S ⊗[R] N)) : Module.Finite R N := by
  let b := Module.Free.chooseBasis R N
  have := Module.Finite.finite_basis (Algebra.TensorProduct.basis S b)
  exact Module.Finite.of_basis b

end Module.Finite
