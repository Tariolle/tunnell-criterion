/-
Copyright (c) 2018 Ellen Arlt. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ellen Arlt, Blair Shi, Sean Leather, Mario Carneiro, Johan Commelin, Lu-Ming Zhang

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.BigOperators.RingEquiv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.Algebra.Algebra.Hom
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Algebra.Ring.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Defs
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.LinearAlgebra.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic

/- Declarations of `Mathlib.Data.Matrix.Basic` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Matrices

This file contains basic results on matrices including bundled versions of matrix operators.

## Implementation notes

For convenience, `Matrix m n α` is defined as `m → n → α`, as this allows elements of the matrix
to be accessed with `A i j`. However, it is not advisable to _construct_ matrices using terms of the
form `fun i j ↦ _` or even `(fun i j ↦ _ : Matrix m n α)`, as these are not recognized by Lean
as having the right type. Instead, `Matrix.of` should be used.

## TODO

Under various conditions, multiplication of infinite matrices makes sense.
These have not yet been implemented.
-/

@[expose] public section

universe u u' v w

variable {l m n : Type*}
variable {R S T A α β γ : Type*}

namespace Matrix

section
variable (R)

end

@[simp]
theorem row_sum [AddCommMonoid α] (s : Finset β) (M : β → Matrix m n α) :
    (∑ i ∈ s, M i).row = ∑ i ∈ s, (M i).row :=
  rfl

end Matrix

open Matrix

namespace Matrix

section Diagonal

variable [DecidableEq n]

variable (n α)

variable (R)

variable {n α R}

section One

variable [Zero α] [One α]

end One

end Diagonal

section Diag

variable (n α)

variable (R)

variable {n α R}

end Diag

open Matrix

section NonAssocSemiring

variable [NonAssocSemiring α]

variable (α n)

end NonAssocSemiring

section Semiring

variable [Semiring α]

section Scalar

variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

end Scalar

end Semiring

section Algebra

variable [Fintype n] [DecidableEq n]
variable [CommSemiring R] [Semiring α] [Semiring β] [Algebra R α] [Algebra R β]

variable (R)

variable (n)

end Algebra

section AddHom

variable [Add α]

-- It is necessary to spell out the name of the coercion explicitly on the RHS
-- for unification to succeed

end AddHom

section AddMonoidHom

variable [AddZeroClass α]

-- It is necessary to spell out the name of the coercion explicitly on the RHS
-- for unification to succeed

end AddMonoidHom

section LinearMap

variable [Semiring R] [AddCommMonoid α] [Module R α]

-- It is necessary to spell out the name of the coercion explicitly on the RHS
-- for unification to succeed

end LinearMap

end Matrix

/-!
### Bundled versions of `Matrix.map`
-/

namespace Equiv

end Equiv

namespace AddMonoidHom

section AddZeroClass
variable [AddZeroClass α] [AddZeroClass β] [AddZeroClass γ]

end AddZeroClass

end AddMonoidHom

namespace AddEquiv

variable [Add α] [Add β] [Add γ]

end AddEquiv

namespace LinearMap

variable [Semiring R] [Semiring S] [Semiring T]
variable {σᵣₛ : R →+* S} {σₛₜ : S →+* T} {σᵣₜ : R →+* T} [RingHomCompTriple σᵣₛ σₛₜ σᵣₜ]

section AddCommMonoid
variable [AddCommMonoid α] [AddCommMonoid β] [AddCommMonoid γ]
variable [Module R α] [Module S β] [Module T γ]

end AddCommMonoid

section
variable [AddCommMonoid α] [AddCommGroup β]
variable [Module R α] [Module S β]

end

end LinearMap

namespace LinearEquiv

variable [Semiring R] [Semiring S] [Semiring T]
variable [AddCommMonoid α] [AddCommMonoid β] [AddCommMonoid γ]
variable [Module R α] [Module S β] [Module T γ]
variable {σᵣₛ : R →+* S} {σₛₜ : S →+* T} {σᵣₜ : R →+* T} [RingHomCompTriple σᵣₛ σₛₜ σᵣₜ]
variable {σₛᵣ : S →+* R} {σₜₛ : T →+* S} {σₜᵣ : T →+* R} [RingHomCompTriple σₜₛ σₛᵣ σₜᵣ]
variable [RingHomInvPair σᵣₛ σₛᵣ] [RingHomInvPair σₛᵣ σᵣₛ]
variable [RingHomInvPair σₛₜ σₜₛ] [RingHomInvPair σₜₛ σₛₜ]
variable [RingHomInvPair σᵣₜ σₜᵣ] [RingHomInvPair σₜᵣ σᵣₜ]

end LinearEquiv

namespace RingHom

variable [Fintype m] [DecidableEq m]
variable [NonAssocSemiring α] [NonAssocSemiring β] [NonAssocSemiring γ]

end RingHom

namespace RingEquiv

variable [Fintype m] [DecidableEq m]
variable [NonAssocSemiring α] [NonAssocSemiring β] [NonAssocSemiring γ]

end RingEquiv

namespace AlgHom

variable [Fintype m] [DecidableEq m]
variable [CommSemiring R] [Semiring α] [Semiring β] [Semiring γ]
variable [Algebra R α] [Algebra R β] [Algebra R γ]

end AlgHom

namespace AlgEquiv

variable [Fintype m] [DecidableEq m]
variable [CommSemiring R] [Semiring α] [Semiring β] [Semiring γ]
variable [Algebra R α] [Algebra R β] [Algebra R γ]

end AlgEquiv

namespace AddSubmonoid

variable {A : Type*} [AddMonoid A]

end AddSubmonoid

namespace AddSubgroup

variable {A : Type*} [AddGroup A]

end AddSubgroup

namespace Subsemiring

variable {R : Type*} [NonAssocSemiring R]
variable [Fintype n] [DecidableEq n]

end Subsemiring

namespace Subring

variable {R : Type*} [NonAssocRing R]
variable [Fintype n] [DecidableEq n]

end Subring

namespace Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

end Submodule

open Matrix

namespace Matrix

section Prod

variable (n m α β)

variable (R)

variable [Fintype n]

variable [CommSemiring R] [DecidableEq n]

end Prod

section Pi

variable {ι : Type*} {β : ι → Type*}

@[simp] theorem toEquiv_piAddEquiv [Π i, Add (β i)] :
    (piAddEquiv (m := m) (n := n) (ι := ι) (β := β) :
      Matrix m n (Π i, β i) ≃ Π i, Matrix m n (β i)) = piEquiv := rfl

@[simp] theorem toAddEquiv_piLinearEquiv (R) [Semiring R] [Π i, AddCommMonoid (β i)]
    [Π i, Module R (β i)] :
    (piLinearEquiv (m := m) (n := n) (ι := ι) (β := β) R :
      Matrix m n (Π i, β i) ≃+ Π i, Matrix m n (β i)) = piAddEquiv := rfl

@[simp] theorem toAddEquiv_piRingEquiv [Π i, AddCommMonoid (β i)] [Π i, Mul (β i)] [Fintype n] :
    (piRingEquiv (n := n) (ι := ι) (β := β) :
      Matrix n n (Π i, β i) ≃+ Π i, Matrix n n (β i)) = piAddEquiv := rfl

variable (R) [CommSemiring R] [Π i, Semiring (β i)] [Π i, Algebra R (β i)]
  [Fintype n] [DecidableEq n]

@[simp] theorem toRingEquiv_piAlgEquiv :
    (piAlgEquiv (n := n) R (ι := ι) (β := β) :
       Matrix n n (Π i, β i) ≃+* Π i, Matrix n n (β i)) = piRingEquiv := rfl

@[simp] theorem toLinearEquiv_piAlgEquiv :
    (piAlgEquiv (n := n) R (ι := ι) (β := β) :
      Matrix n n (Π i, β i) ≃ₗ[R] Π i, Matrix n n (β i)) = piLinearEquiv R := rfl

end Pi

section Transpose

open Matrix

variable (m n α)

variable {m n α}

variable (m n R α)

@[simp]
theorem toAddEquiv_transposeLinearEquiv [Semiring R] [AddCommMonoid α] [Module R α] :
    transposeLinearEquiv m n R α = transposeAddEquiv m n α :=
  rfl

variable {m n R α}
variable (m α)

variable {m α}

variable (R m α)

@[simp]
theorem toRingEquiv_transposeAlgEquiv [CommSemiring R] [CommSemiring α] [Fintype m]
    [DecidableEq m] [Algebra R α] :
    transposeAlgEquiv m R α = transposeRingEquiv m α := rfl

end Transpose

section RowCol

variable (m n R α)

end RowCol

section NonUnitalNonAssocSemiring
variable {ι : Type*} [NonUnitalNonAssocSemiring α] [Fintype n]

end NonUnitalNonAssocSemiring

end Matrix
