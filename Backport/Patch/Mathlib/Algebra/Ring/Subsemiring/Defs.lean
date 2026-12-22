/-
Copyright (c) 2020 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import Mathlib.RingTheory.NonUnitalSubsemiring.Defs
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype

/- Declarations of `Mathlib.Algebra.Ring.Subsemiring.Defs` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Bundled subsemirings

We define bundled subsemirings and some standard constructions: `subtype` and `inclusion`
ring homomorphisms.
-/

@[expose] public section

universe u v w

section AddSubmonoidWithOneClass

variable {S R : Type*} [AddMonoidWithOne R] [SetLike S R] (s : S)

/- `no_index` breaks the default pattern so we can't use the `grind` attribute -/

end AddSubmonoidWithOneClass

variable {R : Type u} {S : Type v} [NonAssocSemiring R]

section SubsemiringClass

-- See note [lower instance priority]

variable [SetLike S R] [hSR : SubsemiringClass S R] (s : S)

namespace SubsemiringClass

-- Prefer subclasses of `NonAssocSemiring` over subclasses of `SubsemiringClass`.

-- Prefer subclasses of `Semiring` over subclasses of `SubsemiringClass`.

end SubsemiringClass

end SubsemiringClass

variable [NonAssocSemiring S]

namespace Subsemiring

end Subsemiring

namespace Subsemiring

variable (s : Subsemiring R)

@[simp, norm_cast]
theorem coe_natCast (n : ℕ) : ((n : s) : R) = (n : R) :=
  rfl

end Subsemiring

namespace Subsemiring

end Subsemiring

namespace RingHom

variable {s : Subsemiring R} {σR : Type*} [SetLike σR R] [SubsemiringClass σR R]

open Subsemiring

end RingHom
