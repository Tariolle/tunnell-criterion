/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Valued.LocallyCompact
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Topology.Algebra.LinearTopology
import Mathlib.RingTheory.Valuation.Discrete.RankOne
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
Let `K` be a nontrivially normed field with an ultrametric norm, with valuation ring `𝒪[K]` (the
closed unit ball) and residue field `𝓀[K]`. This file collects criteria, phrased with the norm, for
`𝒪[K]` to be a discrete valuation ring and for `𝓀[K]` to be finite, and the resulting
finite-dimensionality of `K` over a complete field of scalars.

* A nontrivially normed field embedded isometrically into a field with discrete valuation ring has
  a discrete valuation ring as well: a nontrivially valued subfield of a discretely valued field is
  discretely valued, since its value group is a subgroup of a cyclic group.
* If every element `a` of norm at most `1` satisfies `‖a ^ q - a‖ < 1` for some `q > 1`, every
  residue is a root of `X ^ q - X`, so `𝓀[K]` is finite with at most `q` elements.
* By Riesz's theorem, a field whose valuation ring is a discrete valuation ring with finite
  residue field is finite-dimensional over every complete nontrivially normed field acting
  continuously on it: its valuation ring is a totally bounded neighbourhood of `0`.
* A complete field with a discrete valuation of rank one and finite residue field is locally
  compact, by Mathlib's characterization of proper complete discretely valued fields.

These are the inputs for recognising a subfield of a discretely valued `p`-adic field, such as the
field fixed by a Frobenius lift, as a finite extension of `ℚ_[p]`.

* `NormedField.instRankOneToValued`: the valuation `Valued.v` of a nonarchimedean nontrivially
  normed field has rank one.
* `RingHom.isDiscreteValuationRing_integer_of_norm_map_eq`: a nontrivially normed field embedded
  isometrically into a discretely valued field is discretely valued.
* `Valued.integer.pow_eq_self_of_norm_pow_sub_lt_one`,
  `Valued.integer.finite_residueField_of_norm_pow_sub_lt_one` and
  `Valued.integer.natCard_residueField_le_of_norm_pow_sub_lt_one`: the residue field consists of
  roots of `X ^ q - X`, hence is finite with at most `q` elements.
* `Valued.integer.finiteDimensional_of_finite_residueField`: a field with discrete valuation ring
  and finite residue field is finite-dimensional over a complete nontrivially normed field of
  scalars.
* `Valued.integer.locallyCompactSpace_of_finite_residueField`: a complete field with a rank-one
  discrete valuation and finite residue field is locally compact.

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter I, §1, and Chapter II, §1.
-/

public section

open IsLocalRing Polynomial
open scoped NNReal NormedField Valued

namespace Valued.integer

section Discrete

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

end Discrete

section Residue

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

end Residue

section FiniteDimensional

variable (𝕜 : Type*) {K : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NontriviallyNormedField K] [IsUltrametricDist K] [Module 𝕜 K] [ContinuousSMul 𝕜 K]

end FiniteDimensional

section LocallyCompact

open scoped WithZero

variable {K : Type*} [Field K] [Valued K ℤᵐ⁰]

/-- **Local compactness of a complete discretely valued field.** A complete field whose valuation
`Valued.v` is discrete of rank one, with finite residue field `𝓀[K]`, is locally compact. -/
theorem locallyCompactSpace_of_finite_residueField [CompleteSpace K]
    [(Valued.v : Valuation K ℤᵐ⁰).IsRankOneDiscrete] [Finite 𝓀[K]] : LocallyCompactSpace K := by
  -- `𝒪[K]` is the valuation subring of `Valued.v`, a discrete valuation ring.
  have : IsDiscreteValuationRing 𝒪[K] :=
    inferInstanceAs (IsDiscreteValuationRing (Valued.v : Valuation K ℤᵐ⁰).valuationSubring)
  -- A rank-one normalization supplies a norm whose uniform structure is that of `Valued.v`.
  let _ : (Valued.v : Valuation K ℤᵐ⁰).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (by norm_num : (1 : ℝ≥0) < 2)
  let _ : NormedField K := Valued.toNormedField K ℤᵐ⁰
  have : ProperSpace K :=
    properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  infer_instance

end LocallyCompact

end Valued.integer
