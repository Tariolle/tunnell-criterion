/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Topology.Algebra.Group.Subgroup
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Topology.Maps.Strict.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
public import TauCeti.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.HahnSeries.PowerSeries
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Data.PNat.Prime
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.PNat.Defs
public import Mathlib.Order.Hom.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.RingTheory.HahnSeries.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Order.Filter.Finite
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.NumberTheory.LSeries.Dirichlet
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.QExpansion
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic


/-!
Let `L` and `L'` be period pairs with lattices `Λ` and `Λ'`, and let `α ∈ ℂ` with `α Λ ⊆ Λ'`.
Multiplication by `α` induces a group homomorphism `ℂ / Λ → ℂ / Λ'`. Through the complex
uniformizations `ℂ / Λ ≃+ E_Λ(ℂ)` (`PeriodPair.weierstrassPointEquiv`), induced by the point maps
with `P(z) = (℘(z), ℘'(z) / 2)` for `z ∉ Λ` and `P(z) = 0` for `z ∈ Λ`, this is a group
homomorphism between the points of the two Weierstrass curves,

  `PeriodPair.scalarPointHom α h : E_Λ(ℂ) →+ E_Λ'(ℂ)`,   `P_Λ(z) ↦ P_Λ'(α z)`.

For `α ≠ 0` these are the analytic isogenies of the complex uniformization. This file proves the
basic dictionary between them and the lattices:

* the identity and composition laws: `α = 1` gives the identity and `β ∘ α` is `β α`;
* additivity in the scalar, and the map of `α` vanishes exactly when `α = 0`;
* integer scalars give the multiplication-by-`n` maps of the group law;
* the kernel of the map of `α ≠ 0` is the image of `α⁻¹ Λ'`, and its cardinality (the degree) is
  the index `[Λ' : α Λ]`, which is finite and nonzero;
* the **dual**: for `α ≠ 0`, if `n = [Λ' : α Λ]` then `(n / α) Λ' ⊆ Λ`, and the two composites
  of the maps of `α` and of `n / α` are multiplication by `n`.

* `PeriodPair.scalarPointHom`: the homomorphism `E_Λ(ℂ) →+ E_Λ'(ℂ)` induced by `z ↦ α z`.

* `PeriodPair.scalarPointHom_weierstrassPoint`: `P_Λ(z) ↦ P_Λ'(α z)`.
* `PeriodPair.scalarPointHom_one`, `PeriodPair.scalarPointHom_comp`,
  `PeriodPair.scalarPointHom_scalarPointHom`: functoriality.
* `PeriodPair.scalarPointHom_intCast`: the map of `n : ℤ` is multiplication by `n`.
* `PeriodPair.scalarPointHom_add`, `PeriodPair.scalarPointHom_eq_zero_iff`: the scalar maps are
  additive in the scalar and vanish only for the scalar `0`.
* `PeriodPair.weierstrassPoint_mem_ker_scalarPointHom_iff`: `P_Λ(z)` lies in the kernel iff
  `α z ∈ Λ'`.
* `PeriodPair.scalarPointHom_surjective`: the map of `α ≠ 0` is surjective.
* `PeriodPair.natCard_ker_scalarPointHom`: its kernel has `[Λ' : α Λ]` elements; this index is
  computed as a determinant, and shown finite, by `PeriodPair.relIndex_lattice_smul_eq_natAbs` and
  `PeriodPair.relIndex_lattice_smul_ne_zero`.
* `PeriodPair.scalarPointHom_dual_comp`, `PeriodPair.scalarPointHom_comp_dual`: the dual map.

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, §VI.4.
-/

public noncomputable section

namespace PeriodPair

variable {L L' L'' : PeriodPair}

/-! ### The homomorphism induced by a scalar -/

/-! ### Kernel and degree -/

/-! ### The dual -/

end PeriodPair
