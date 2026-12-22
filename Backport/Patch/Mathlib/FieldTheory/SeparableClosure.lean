/-
Copyright (c) 2023 Jz Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jz Pan

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Backport.Patch.Mathlib.Algebra.Algebra.Hom
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.Algebra.Order.Hom.MonoidWithZero
public import Backport.Patch.Mathlib.Algebra.Polynomial.Basic
public import Backport.Patch.Mathlib.Algebra.Polynomial.Coeff
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.Operations
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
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
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.Constructions
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.LinearAlgebra.Prod
public import Backport.Patch.Mathlib.LinearAlgebra.TensorProduct.Tower
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic

/- Declarations of `Mathlib.FieldTheory.SeparableClosure` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Separable closure

This file contains basics about the (relative) separable closure of a field extension.

## Main definitions

- `separableClosure`: the relative separable closure of `F` in `E`, or called maximal separable
  subextension of `E / F`, is defined to be the intermediate field of `E / F` consisting of all
  separable elements.

- `SeparableClosure`: the absolute separable closure, defined to be the relative separable
  closure inside the algebraic closure.

- `Field.sepDegree F E`: the (infinite) separable degree $[E:F]_s$ of an algebraic extension
  `E / F` of fields, defined to be the degree of `separableClosure F E / F`. Later we will show
  that (`Field.finSepDegree_eq`, not in this file), if `Field.Emb F E` is finite, then this
  coincides with `Field.finSepDegree F E`.

- `Field.insepDegree F E`: the (infinite) inseparable degree $[E:F]_i$ of an algebraic extension
  `E / F` of fields, defined to be the degree of `E / separableClosure F E`.

- `Field.finInsepDegree F E`: the finite inseparable degree $[E:F]_i$ of an algebraic extension
  `E / F` of fields, defined to be the degree of `E / separableClosure F E` as a natural number.
  It is zero if such field extension is not finite.

## Main results

- `le_separableClosure_iff`: an intermediate field of `E / F` is contained in the
  separable closure of `F` in `E` if and only if it is separable over `F`.

- `separableClosure.normalClosure_eq_self`: the normal closure of the separable
  closure of `F` in `E` is equal to itself.

- `separableClosure.isGalois`: the separable closure in a normal extension is Galois
  (namely, normal and separable).

- `separableClosure.isSepClosure`: the separable closure in a separably closed extension
  is a separable closure of the base field.

- `IntermediateField.isSeparable_adjoin_iff_isSeparable`: `F(S) / F` is a separable extension if and
  only if all elements of `S` are separable elements.

- `separableClosure.eq_top_iff`: the separable closure of `F` in `E` is equal to `E`
  if and only if `E / F` is separable.

## Tags

separable degree, degree, separable closure
-/

@[expose] public section

open Module Polynomial IntermediateField Field

noncomputable section

universe u v w

variable (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E]
variable (K : Type w) [Field K] [Algebra F K]

section separableClosure

variable {F E K}

variable (F E K)

/-- If `K / F` is separable, then the normal closure of `K` over `F` in `E`
is separable over `F`. -/
instance IntermediateField.normalClosure.isSeparable [Algebra.IsSeparable F K] :
    Algebra.IsSeparable F (normalClosure F K E) := by
  simp_rw [← le_separableClosure_iff, normalClosure_le_iff, le_separableClosure_iff]
  exact fun f ↦ AlgEquiv.Algebra.isSeparable f.equivFieldRange

end separableClosure

namespace Field

end Field

namespace IntermediateField

section Tower

variable [Algebra E K] [IsScalarTower F E K]

variable {F}

variable (K : Type v) [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K]

end Tower

end IntermediateField
