/-
Copyright (c) 2021 Oliver Nash. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oliver Nash

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.Submodule
public import Backport.Patch.Mathlib.Algebra.Algebra.Hom
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.Lie.Basic
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.Algebra.Order.Hom.MonoidWithZero
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Algebra.Ring.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Defs
public import Backport.Patch.Mathlib.Algebra.Squarefree.Basic
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.LinearAlgebra.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic

/- Declarations of `Mathlib.Algebra.Lie.Ideal` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Lie Ideals

This file defines Lie ideals, which are Lie submodules of a Lie algebra over itself.
They are defined as a special case of `LieSubmodule`, and inherit much of their structure from it.

We also prove some basic properties of Lie ideals, including how they behave under
Lie algebra homomorphisms (`map`, `comap`) and how they relate to the lattice structure
on Lie submodules.

## Main definitions

* `LieIdeal`
* `LieIdeal.map`
* `LieIdeal.comap`

## Tags

Lie algebra, ideal, submodule, Lie submodule
-/

@[expose] public section

section LieSubmodule

variable (R L M : Type*)
variable [CommRing R] [LieRing L] [AddCommGroup M] [Module R M]
variable [LieRingModule L M]

section LieIdeal
variable [LieAlgebra R L] [LieModule R L M]

end LieIdeal

namespace LieSubalgebra

variable {L}
variable [LieAlgebra R L]
variable (K : LieSubalgebra R L)

end LieSubalgebra

end LieSubmodule

section LieSubmoduleMapAndComap

variable {R L L' L'' M : Type*} [CommRing R] [LieRing L]
variable [LieAlgebra R L] [LieRing L'] [LieAlgebra R L'] [LieRing L''] [LieAlgebra R L'']
variable [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

namespace LieIdeal

variable (f : L →ₗ⁅R⁆ L') (g : L' →ₗ⁅R⁆ L'') (e : L ≃ₗ⁅R⁆ L')
variable (I I₂ : LieIdeal R L) (J : LieIdeal R L')

variable {f I I₂ J}

variable (f I I₂ J)

variable {f g e I I₂ J}

end LieIdeal

namespace LieHom
variable (f : L →ₗ⁅R⁆ L') (g : L' →ₗ⁅R⁆ L'') (I : LieIdeal R L) (J : LieIdeal R L')

@[simp]
lemma comap_bot : LieIdeal.comap f ⊥ = ker f :=
  rfl

end LieHom

namespace LieEquiv

variable (e : L ≃ₗ⁅R⁆ L')

@[simp]
lemma toLieHom_refl : (LieEquiv.refl : L ≃ₗ⁅R⁆ L).toLieHom = LieHom.id :=
  rfl

@[simp]
lemma coe_mk (f g h h₂) : ⇑(⟨f, g, h, h₂⟩ : L ≃ₗ⁅R⁆ L') = f :=
  rfl

@[simp]
lemma coe_symm_mk (f g h h₂) : ⇑(⟨f, g, h, h₂⟩ : L ≃ₗ⁅R⁆ L').symm = g :=
  rfl

end LieEquiv

namespace LieIdeal
variable {f : L →ₗ⁅R⁆ L'} {I I₂ : LieIdeal R L} {J : LieIdeal R L'}

variable (f I J)

variable {I}

end LieIdeal

end LieSubmoduleMapAndComap

section TopEquiv

variable {R L : Type*}
variable [CommRing R] [LieRing L] [LieAlgebra R L]

end TopEquiv
