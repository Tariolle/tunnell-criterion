/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.FieldTheory.AlgebraicClosure
import TauCeti.FieldTheory.RatFunc.Transcendental
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
The *field of constants* of an algebraic function field `F / k` is the relative algebraic closure
`algebraicClosure k F` of `k` in `F`: the elements of `F` that are algebraic over `k`. This file
proves that it is a finite extension of `k`, records the dictionary for the hypothesis that it is
no larger than `k` (the literature's "`k` is the full field of constants"), and shows that
replacing `k` by the field of constants normalizes any function field to one whose field of
constants is exact.

It then follows the field of constants along a change of the base field.  An intermediate base
field `k'` of `F / k` — one over which `F` is again a function field, which by
`TauCeti.isFunctionField_base_iff_isAlgebraic` means exactly that `k' / k` is algebraic — is
automatically finite over `k`, and as soon as `k'` is its own field of constants it *is* the
field of constants of `F / k`.  In the tower of an extension `F' / k'` of `F / k`, the field of
constants of `F' / k'` cuts down along `F ⊆ F'` to the field of constants of `F / k`; when both
bases are exact this says that `k' ∩ F = k`, so the tower map `k → k'` is the induced inclusion
of the two fields of constants.  The base extension `k' / k` is always algebraic, and finite
once `F' / F` is — a theorem, not a hypothesis, and the finiteness that makes the factor
`[k' : k]` in the conorm degree identity and in the Hurwitz genus formula meaningful.

* `TauCeti.IsFunctionField.finiteDimensional_of_isAlgebraic`: an intermediate extension of a
  function field `F / k` which is algebraic over `k` is finite over `k`.
* `TauCeti.IsFunctionField.finiteDimensional_algebraicClosure`: the field of constants of a
  function field is finite over the base field.
* `TauCeti.isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one`: the exactness hypothesis on
  the field of constants read off its degree (complementing
  `TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn` and
  `TauCeti.isIntegrallyClosedIn_iff_forall_isAlgebraic`).
* `TauCeti.isIntegrallyClosedIn_of_isAlgClosed`: an algebraically closed base field is exact in
  every domain algebra.
* `TauCeti.IsFunctionField.algebraicClosure` and
  `TauCeti.isIntegrallyClosedIn_algebraicClosure`: `F` is a function field over its field of
  constants, and there the field of constants is exact; the two are packaged as
  `TauCeti.IsFunctionField.exists_intermediateField_isIntegrallyClosedIn`.
* `TauCeti.IsFunctionField.finiteDimensional_base` and
  `TauCeti.IsFunctionField.algebraicClosure_eq_restrictScalars_bot`: an intermediate base field
  of `F / k` is finite over `k`, and is the field of constants of `F / k` as soon as it is its
  own; `TauCeti.IsFunctionField.isAlgebraic_iff_mem_range_algebraMap` is the elementwise form.
* `TauCeti.IsFunctionField.isAlgebraic_baseExtension` and
  `TauCeti.IsFunctionField.finiteDimensional_baseExtension`: in an extension `F' / k'` of
  `F / k`, the base extension `k' / k` is algebraic, and finite once `F' / F` is (Stichtenoth,
  Definition 3.1.1).
* `TauCeti.IsFunctionField.isAlgebraic_algebraMap_iff_isAlgebraic`: the field of constants of
  `F' / k'` cuts down along `F ⊆ F'` to the field of constants of `F / k`; for exact `k`
  `TauCeti.IsFunctionField.algebraMap_mem_range_algebraMap_iff` reads this as `k' ∩ F = k`.
* `TauCeti.algebraicClosure_ratFunc`: `k` is the field of constants of `k(x)`.

The statements follow Stichtenoth, *Algebraic Function Fields and Codes*, second edition:
Corollary 1.1.16 for the finiteness of the field of constants, the standing hypothesis of
Section 1.4 for its exactness, Proposition 1.2.1(d) for the rational function field,
Definition 3.1.1 for an extension of function fields.
-/

public section

noncomputable section

namespace TauCeti

open IntermediateField Polynomial

open scoped RatFunc

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

/-! ### Finiteness of the field of constants -/

namespace IsFunctionField

/-- The field of constants of an algebraic function field is a finite extension of the base
field (Stichtenoth, Corollary 1.1.16). -/
theorem finiteDimensional_algebraicClosure (hF : IsFunctionField k F) :
    FiniteDimensional k (_root_.algebraicClosure k F) :=
  have := hF.essFiniteType
  inferInstance

end IsFunctionField

/-! ### Exactness of the field of constants -/

/-- The exactness hypothesis on the field of constants, read off its degree. -/
theorem isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one :
    IsIntegrallyClosedIn k F ↔ Module.finrank k (algebraicClosure k F) = 1 := by
  rw [IntermediateField.finrank_eq_one_iff, algebraicClosure_eq_bot_iff_isIntegrallyClosedIn]

/-! ### The normalization device -/

/-! ### Intermediate base fields -/

section IntermediateBase

variable {k' : Type*} [Field k'] [Algebra k k'] [Algebra k' F] [IsScalarTower k k' F]

end IntermediateBase

/-! ### Extensions of function fields -/

section Extension

variable {k' F' : Type*} [Field k'] [Field F'] [Algebra k k'] [Algebra k' F'] [Algebra F F']
variable [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F']

section IsAlgebraic

variable [Algebra.IsAlgebraic F F']

end IsAlgebraic

end Extension

/-! ### The rational function field -/

end TauCeti
