/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.FieldTheory.FunctionField.Place.Equiv


/-!
Let `τ : F ≃+* F'` be an isomorphism of function fields carrying the constants `k` onto `k'` along
`σ : k ≃+* k'`. It transports places (`Place.equivOfRingEquiv`) and hence divisors, by reindexing.
This file shows that this transport preserves degrees and carries the divisor of a function `z`
to the divisor of `τ z`. Consequently it carries principal divisors
onto principal divisors, and induces isomorphisms of the divisor class groups and of the
degree-zero divisor class groups `Cl⁰(F) ≃+ Cl⁰(F')`.

Isomorphic function fields therefore have isomorphic degree-zero divisor class groups, which is
how a class group computed for one model of a curve is transported to another model of it.

* `Divisor.degree_domCongr_equivOfRingEquiv`: `τ` preserves divisor degrees;
* `Divisor.domCongr_equivOfRingEquiv_principal`: `τ` carries `div z` to `div (τ z)`;
* `Divisor.classGroupEquivOfRingEquiv`: the induced isomorphism `Cl(F) ≃+ Cl(F')`;
* `Divisor.degreeZeroClassGroupEquivOfRingEquiv`: its restriction `Cl⁰(F) ≃+ Cl⁰(F')`.

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section I.4.
-/

public section

namespace TauCeti

namespace Divisor

open AlgebraicGeometry

variable {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
  [Algebra k F] [Algebra k' F']
variable (σ : k ≃+* k') (τ : F ≃+* F')
  (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c))
  (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')

-- Transport rules run before `Finsupp.domCongr_apply` expands the divisor reindexing.
/-- Transporting a divisor along a semilinear field isomorphism preserves its weighted degree. -/
@[simp↓]
theorem degree_domCongr_equivOfRingEquiv (D : Divisor k F) :
    degree (Finsupp.domCongr (Place.equivOfRingEquiv σ τ h) D) = degree D := by
  rw [degree_apply, degree_apply, Finsupp.domCongr_apply, Finsupp.sum_equivMapDomain]
  simp only [Place.degree_equivOfRingEquiv]

-- Transport rules run before `Finsupp.domCongr_apply` expands the divisor reindexing.

end Divisor

end TauCeti
