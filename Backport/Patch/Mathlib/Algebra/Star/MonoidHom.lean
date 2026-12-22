/-
Copyright (c) 2025 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Algebra.Star.MonoidHom
public import Mathlib.Algebra.Star.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set

/- Declarations of `Mathlib.Algebra.Star.MonoidHom` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Morphisms of star monoids

This file defines the type of morphisms `StarMonoidHom` between monoids `A` and `B` where both
`A` and `B` are equipped with a `star` operation. These morphisms are star-preserving monoid
homomorphisms and are equipped with the notation `A →⋆* B`.

The primary motivation for these morphisms is to provide a target type for morphisms which induce
a corresponding morphism between the unitary groups in a star monoid.

## Main definitions

  * `StarMonoidHom`
  * `StarMulEquiv`

## Tags

monoid, star
-/

@[expose] public section

variable {F A B C D : Type*}

namespace StarMonoidHom

variable [Monoid A] [Star A] [Monoid B] [Star B]

section Id

variable (A)

end Id

section Comp

variable [Monoid C] [Star C] [Monoid D] [Star D]

end Comp

end StarMonoidHom

namespace StarMulEquiv

section Basic

variable [Mul A] [Mul B] [Mul C] [Mul D]
variable [Star A] [Star B] [Star C] [Star D]

end Basic

section Bijective

variable [Monoid A] [Monoid B] [Star A] [Star B]

@[simp]
lemma toMulEquiv_ofBijective {f : A →⋆* B} (hf : Function.Bijective f) :
    (ofBijective f hf).toMulEquiv = .ofBijective f hf := rfl

end Bijective

end StarMulEquiv
