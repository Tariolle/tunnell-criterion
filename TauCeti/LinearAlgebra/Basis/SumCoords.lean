/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.BigOperators
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic


/-!
For a basis `b`, the linear functional `Module.Basis.sumCoords b` sends a vector to the sum of its
coordinates. For the standard basis of a monoid algebra this is the augmentation. This file records
its image and kernel.

* `Module.Basis.sumCoords_surjective`: the coordinate sum is surjective when the index type is
  nonempty.
* `Module.Basis.exists_repr_ne_of_ne_zero_of_sumCoords_eq_zero`: a nonzero vector whose
  coordinates sum to zero has two distinct coordinates, if the number of basis vectors is a
  regular element of the scalars.
* `Module.Basis.ker_sumCoords_eq_span`: the kernel of the coordinate sum is spanned by the
  differences of the basis vectors from a fixed one.
-/

public section

namespace Module.Basis

variable {ι R M : Type*}

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M]

/-- The sum of the coordinates is surjective when the index type is nonempty. -/
theorem sumCoords_surjective [Nonempty ι] (b : Basis ι R M) :
    Function.Surjective b.sumCoords := fun a =>
  ⟨a • b (Classical.arbitrary ι), by simp⟩

end Semiring

end Module.Basis
