/-
Copyright (c) 2025 Antoine Chambert-Loir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antoine Chambert-Loir

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.Algebra.Star.Unitary
import Mathlib.Tactic.FieldSimp
public import Backport.Patch.Mathlib.Algebra.Algebra.Hom
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.Algebra.Order.Hom.MonoidWithZero
public import Backport.Patch.Mathlib.Algebra.QuadraticAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Algebra.Ring.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Defs
public import Backport.Patch.Mathlib.Algebra.Star.MonoidHom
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
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic

/- Declarations of `Mathlib.Algebra.QuadraticAlgebra.Basic` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Quadratic algebras: involution, norm, trace, change of generator, etc.

Let `R` be a commutative ring. We define:

* `QuadraticAlgebra.star`: the quadratic involution

* `QuadraticAlgebra.norm`: the norm

* `QuadraticAlgebra.trace`: the trace, as an `R`-linear map

* `QuadraticAlgebra.changeGenerator` and `QuadraticAlgebra.changeGeneratorEquiv`: the `R`-algebra
  map, respectively isomorphism (when `u` is a unit), induced by the change of generator
  `ω ↦ u • ω + k`

* `QuadraticAlgebra.mapRingHom`: the ring homomorphism induced by a ring homomorphism `R →+* S`

* `QuadraticAlgebra.baseChange`: the `R`-algebra homomorphism induced by a base change `R → S`

We prove:

* `QuadraticAlgebra.isUnit_iff_norm_isUnit`:
  `w : QuadraticAlgebra R a b` is a unit iff `w.norm` is a unit in `R`.

* `QuadraticAlgebra.norm_mem_nonZeroDivisors_iff`:
  `w : QuadraticAlgebra R a b` isn't a zero divisor iff
  `w.norm` isn't a zero divisor in `R`.

* If `K` is a field, and `∀ r, r ^ 2 ≠ a + b * r`, then `QuadraticAlgebra K a b` is a field.
-/

@[expose] public section

namespace QuadraticAlgebra

variable {K R : Type*} {a b : R}

section omega

section

variable [Zero R] [One R]

end

variable [CommSemiring R]

variable {A : Type*} [Ring A] [Algebra R A]

end omega

section lift

variable [CommRing R] {A : Type*} [Ring A] [Algebra R A]

end lift

section star

variable [CommRing R]

/-- Conjugation as an `R`-algebra automorphism of `QuadraticAlgebra R a b`. -/
def starAlgEquiv : QuadraticAlgebra R a b ≃ₐ[R] QuadraticAlgebra R a b where
  __ := starRingAut
  commutes' _ := by ext <;> simp

end star

section norm

variable [CommRing R]

open nonZeroDivisors

end norm

section trace

variable [CommRing R]

attribute [local grind =] re_add im_add im_star re_star re_smul im_smul RingHom.id_apply
  algebraMap_re algebraMap_im

variable (z : QuadraticAlgebra R a b)

end trace

section changeGenerator

variable [CommRing R]

-- The quadratic relation satisfied by the new generator `u • ω + k`; this is what makes
-- `changeGenerator` well defined. Stated with `x * x` rather than `x ^ 2` to match the shape of
-- the subtype condition of `lift` (`{ u // u * u = a • 1 + b • u }`), so it feeds
-- `changeGenerator` verbatim.

end changeGenerator

section mapRingHom

variable {R S T : Type*}

section CommSemiring

variable [CommSemiring R] [CommSemiring S] (f : R →+* S) (a b : R)

end CommSemiring

section CommRing

variable [CommRing R] [CommRing S] (f : R →+* S) (a b : R) (x : QuadraticAlgebra R a b)

end CommRing

end mapRingHom

section baseChange

variable {R : Type*} (S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] (a b : R)

end baseChange

section field

variable [Field K] {a b : K} [Hab : Fact (∀ r, r ^ 2 ≠ a + b * r)]

-- The `b = 0` bridge makes the `Field` instance inferable from `¬ IsSquare a` alone.
-- Over `ℚ`, the algebra structure of `QuadraticAlgebra.instAlgebra` and the one coming from the
-- `Field` structure through `DivisionRing.toRatAlgebra` are the same instance.
end field

end QuadraticAlgebra
