/-
Copyright (c) 2018 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Callum Sutton, Yury Kudryashov

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.Algebra.GroupWithZero.Equiv
public import Mathlib.Algebra.GroupWithZero.InjSurj
public import Mathlib.Algebra.Notation.Prod
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Util.Delaborators
import Mathlib.Tactic.DSimpPercent
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set

/- Declarations of `Mathlib.Algebra.Ring.Equiv` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# (Semi)ring equivs

In this file we define an extension of `Equiv` called `RingEquiv`, which is a datatype representing
an isomorphism of `Semiring`s, `Ring`s, `DivisionRing`s, or `Field`s.

## Notation

* ``infixl ` ≃+* `:25 := RingEquiv``

The extended equiv have coercions to functions, and the coercion is the canonical notation when
treating the isomorphism as maps.

## Implementation notes

The fields for `RingEquiv` now avoid the unbundled `isMulHom` and `isAddHom`, as these are
deprecated.

Definition of multiplication in the groups of automorphisms agrees with function composition,
multiplication in `Equiv.Perm`, and multiplication in `CategoryTheory.End`, not with
`CategoryTheory.CategoryStruct.comp`.

## Tags

Equiv, MulEquiv, AddEquiv, RingEquiv, MulAut, AddAut, RingAut
-/

@[expose] public section

-- guard against import creep
variable {F α β R S S' : Type*}

namespace RingEquivClass

variable [EquivLike F R S]

-- See note [lower instance priority]
attribute [instance 100] toAddEquivClass

-- See note [lower instance priority]

-- See note [lower instance priority]

end RingEquivClass

namespace RingEquiv

section Basic

variable [Mul R] [Mul S] [Add R] [Add S] [Mul S'] [Add S']




variable (R)


variable {R}





end Basic

section Opposite

open MulOpposite

section NonUnitalCommSemiring

variable (R) [NonUnitalCommSemiring R]

end NonUnitalCommSemiring

end Opposite

section NonUnitalSemiring

variable [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S] (f : R ≃+* S) (x : R)

variable {x}

variable [FunLike F R S]

-- TODO: Make simp once `toEquiv` is simp nf

end NonUnitalSemiring

section Semiring

variable [NonAssocSemiring R] [NonAssocSemiring S] (f : R ≃+* S) (x : R)

variable {x}

/-! `RingEquiv.coe_mulEquiv_refl` and `RingEquiv.coe_addEquiv_refl` are proved above
in higher generality -/

/-! `RingEquiv.coe_mulEquiv_trans` and `RingEquiv.coe_addEquiv_trans` are proved above
in higher generality -/

end Semiring

section NonUnitalRing

variable [NonUnitalNonAssocRing R] [NonUnitalNonAssocRing S] (f : R ≃+* S) (x y : R)

end NonUnitalRing

section Ring

variable [NonAssocRing R] [NonAssocRing S] (f : R ≃+* S)

end Ring

section NonUnitalSemiringHom

variable [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S] [NonUnitalNonAssocSemiring S']

end NonUnitalSemiringHom

section SemiringHom

variable [NonAssocSemiring R] [NonAssocSemiring S] [NonAssocSemiring S']

-- TODO : rename lemma

-- TODO : rename lemma

-- TODO : rename lemma

-- TODO : rename lemma

-- TODO: remove lemma when we remove the RingHom.ofClass coercion
@[simp]
theorem toRingHom_refl' : (RingEquiv.refl R).toRingHom = RingHom.id R :=
  rfl

-- TODO: Delete this lemma after moving `coe` from `.ofClass` to `.toMonoidHom`, in #43765.
@[simp]
theorem toMonoidHom_refl' : (RingEquiv.refl R).toMonoidHom = MonoidHom.id R :=
  rfl

-- TODO: Delete this lemma after moving `coe` from `.ofClass` to `.toAddMonoidHom`, in #43765.
@[simp]
theorem toAddMonoidHom_refl' : (RingEquiv.refl R).toAddMonoidHom = AddMonoidHom.id R :=
  rfl

-- TODO: remove lemma when we remove the RingHom.ofClass coercion
@[simp]
theorem toRingHom_trans' (e₁ : R ≃+* S) (e₂ : S ≃+* S') :
    (e₁.trans e₂).toRingHom = e₂.toRingHom.comp e₁.toRingHom :=
  rfl

end SemiringHom

variable [Semiring R] [Semiring S]


end RingEquiv

namespace MulEquiv

end MulEquiv

namespace AddEquiv

end AddEquiv

namespace RingEquiv

variable [Add R] [Add S] [Mul R] [Mul S]

end RingEquiv

namespace RingEquiv

section NonUnital

variable [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S]

end NonUnital

section Unital

variable [NonAssocSemiring R] [NonAssocSemiring S]

-- Priority `low` to ensure generic `map_{add, mul, zero, one}` lemmas are applied first

-- Priority `low` to ensure generic `map_{add, mul, zero, one}` lemmas are applied first

end Unital

end RingEquiv

namespace MulEquiv

variable {A B : Type*} [MulZeroClass A] [MulZeroClass B]

end MulEquiv
