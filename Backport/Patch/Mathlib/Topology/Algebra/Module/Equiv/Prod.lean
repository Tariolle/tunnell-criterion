/-
Copyright (c) 2025 Michael Rothgang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Rothgang

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv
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

/- Declarations of `Mathlib.Topology.Algebra.Module.Equiv.Prod` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Continuous linear equivalences on products of topological modules

## Main Definitions
* `prodCongr`: `Equiv.prodCongr` as a continuous linear equivalence.
* `prodComm`: `LinearEquiv.prodComm` as a continuous linear equivalence.
* `prodAssoc`: `LinearEquiv.prodAssoc` as a continuous linear equivalence.
* `prodProdProdComm`: `LinearEquiv.prodProdProdComm` as a continuous linear equivalence.
* `prodUnique`: `Equiv.prodUnique` as a continuous linear equivalence.
* `uniqueProd`: `Equiv.uniqueProd` as a continuous linear equivalence.
-/

@[expose] public section

variable {R : Type*} [Semiring R]
  {M₁ : Type*} [TopologicalSpace M₁] [AddCommMonoid M₁] [Module R M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂]
  {M₃ : Type*} [TopologicalSpace M₃] [AddCommMonoid M₃] [Module R M₃]
  {M₄ : Type*} [TopologicalSpace M₄] [AddCommMonoid M₄] [Module R M₄]

namespace ContinuousLinearEquiv


section prodComm

variable (R M₁ M₂)

@[simp]
theorem prodComm_trans_prodComm : (prodComm R M₁ M₂).trans (prodComm R M₂ M₁) = .refl _ _ := rfl

end prodComm

section prodAssoc

variable (R M₁ M₂ M₃)

end prodAssoc

section prodProdProdComm

variable (R M₁ M₂ M₃ M₄)

end prodProdProdComm

section Unique

variable (R M₁ M₂) [Unique M₂]

end Unique

end ContinuousLinearEquiv
