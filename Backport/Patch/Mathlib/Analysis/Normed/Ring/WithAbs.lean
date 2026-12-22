/-
Copyright (c) 2024 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Analysis.Normed.Ring.WithAbs
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Analysis.Normed.Ring.TransferInstance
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
public import Backport.Patch.Mathlib.Data.EReal.Basic
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.LinearAlgebra.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Backport.Patch.Mathlib.Topology.Constructions
public import Backport.Patch.Mathlib.Topology.Constructions.SumProd

/- Declarations of `Mathlib.Analysis.Normed.Ring.WithAbs` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# `WithAbs` type synonym

`WithAbs v` is a copy of the semiring `R` with the same underlying ring structure, but assigned
`v`-dependent instances (such as `NormedRing`) where `v` is an absolute value on `R`.

## Main definitions
- `WithAbs` : type synonym for a semiring which depends on an absolute value. This is
  a function that takes an absolute value on a semiring and returns the semiring. This can be used
  to assign and infer instances on a semiring that depend on absolute values.
- `WithAbs.equiv v` : The canonical ring equivalence between `WithAbs v` and `R`.
-/

@[expose] public section

variable {R : Type*} {S : Type*} [Semiring S] [PartialOrder S]

section Notation

open Lean.PrettyPrinter.Delaborator

end Notation

namespace WithAbs

section Semiring

variable [Semiring R] (v : AbsoluteValue R S)

variable {T U : Type*} [Semiring T] [Semiring U] (w : AbsoluteValue T S) (u : AbsoluteValue U S)
  (f : R →+* T) (g : T →+* U)

variable (f : R ≃+* T) (g : T ≃+* U)

end Semiring

section CommSemiring

variable [CommSemiring R] (v : AbsoluteValue R S)

end CommSemiring

section Ring

variable [Ring R]

variable (v : AbsoluteValue R S)

end Ring

section CommRing

variable [CommRing R] (v : AbsoluteValue R S)

end CommRing

section Module

variable {R T : Type*} [Semiring R] (v : AbsoluteValue R S)

variable [Semiring T] [Module R T] (v : AbsoluteValue T S)

variable {v}

end Module

section algebra

variable {R T : Type*} [CommSemiring R] [Semiring T] [Algebra R T]

end algebra

end WithAbs

namespace AbsoluteValue

variable {L K S : Type*} [CommSemiring K] [Semiring L] [Algebra K L] [FaithfulSMul K L]
  [PartialOrder S] [Semiring S]

variable (K)

@[simp]
theorem under_apply (w : AbsoluteValue L S) (x : K) : w.under K x = w (algebraMap K L x) :=
  rfl

variable {K}

theorem over_def (w : AbsoluteValue L S) (v : AbsoluteValue K S) [w.LiesOver v] : v = w.under K :=
  (LiesOver.under_eq w v).symm

section tower

variable {M : Type*} [CommSemiring M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
  [FaithfulSMul K M] [FaithfulSMul M L]

variable (K M) in
@[simp]
theorem under_under (w : AbsoluteValue L S) : (w.under M).under K = w.under K := by
  ext x
  simp [← IsScalarTower.algebraMap_apply]

-- port: d13f23b7 has the class `LiesOver` without its `mk_iff` lemma
attribute [mk_iff] LiesOver

variable (M) in
@[simp]
theorem under_liesOver_iff {w : AbsoluteValue L S} {v : AbsoluteValue K S} :
    (w.under M).LiesOver v ↔ w.LiesOver v := by
  simp [liesOver_iff]

theorem LiesOver.trans (v : AbsoluteValue K S) (u : AbsoluteValue M S) (w : AbsoluteValue L S)
    [w.LiesOver u] [u.LiesOver v] : w.LiesOver v := by
  rwa [← under_liesOver_iff M, ← over_def w u]

end tower

end AbsoluteValue
