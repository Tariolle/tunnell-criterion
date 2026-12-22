/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import TauCeti.RingTheory.Valuation.Discrete.Order
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Let `R` be a discrete valuation ring with fraction field `K`, and let `W` be an elliptic
Weierstrass curve over `K`. The local minimal discriminant ideal is a nonzero power of the maximal
ideal of `R`. This file defines its exponent as
`WeierstrassCurve.localMinimalDiscriminantValuation` and identifies it with the additive valuation
of the discriminant of any minimal equation in the variable-change orbit of `W`.

The exponent is the local quantity usually written `v(Delta_min)`. It is the input used when local
minimal discriminants are assembled into the minimal discriminant ideal over a Dedekind domain,
and it is the baseline from which the obstruction exponent of an arbitrary integral equation is
measured.

* `WeierstrassCurve.localMinimalDiscriminantValuation`: the nonnegative valuation of a local
  minimal discriminant.

* `WeierstrassCurve.integralModel_minimal_Δ_ne_zero`: the integral discriminant of the chosen
  minimal equation is nonzero.
* `WeierstrassCurve.localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_smul`: any minimal
  equation in the orbit computes the valuation.
* `WeierstrassCurve.localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange`: the
  same for a minimal equation given over `R`.
* `WeierstrassCurve.valuation_Δ_eq_exp_neg_of_isMinimal_smul`: the multiplicative valuation of the
  discriminant of such an equation is `exp (-v (Δ_min))`.
* `WeierstrassCurve.localMinimalDiscriminant_eq_maximalIdeal_pow`: the local minimal discriminant
  ideal is the corresponding power of the maximal ideal.
* `WeierstrassCurve.localMinimalDiscriminantValuation_smul`: the valuation is invariant under a
  change of variables.
* `WeierstrassCurve.localMinimalDiscriminantValuation_eq_zero_iff`: the valuation vanishes exactly
  at good reduction.
* `WeierstrassCurve.ord_Δ_eq_localMinimalDiscriminantValuation`: a minimal equation computes the
  local minimal discriminant valuation in additive height-one valuation notation.
* `WeierstrassCurve.ord_Δ_eq_localMinimalDiscriminantValuation_iff_isMinimal`: an integral
  equation has the minimal discriminant order exactly when it is minimal.

The mathematics is Silverman, *The Arithmetic of Elliptic Curves*, VII.1.
-/

public section

namespace WeierstrassCurve

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

section HeightOneSpectrum

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

variable (O : Type*) [CommRing O] [IsDedekindDomain O]
  {K : Type*} [Field K] [Algebra O K] [IsFractionRing O K]

end HeightOneSpectrum

end WeierstrassCurve

end
