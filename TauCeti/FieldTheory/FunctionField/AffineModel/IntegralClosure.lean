/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Proof-only: Dedekind integral closures without separability.
-- Proof-only: finiteness of the normalization of `k[x]` without separability.

public import TauCeti.FieldTheory.FunctionField.AffineModel.Prime
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.IntegralClosure.MvPolynomial


/-!
Let `F / k` be an algebraic function field and `x ∈ F` transcendental over `k`. The integral
closure

`R_x = integralClosure k[x] F`

of the polynomial ring `k[x] = Algebra.adjoin k {x}` in `F` is the standard **affine model** of
`F / k` attached to `x`: the coordinate ring of the part of the curve where `x` has no pole. This
file shows that `R_x` has every property the affine-model API of
`TauCeti/FieldTheory/FunctionField/AffineModel/` asks of a model, with no separability hypothesis
on `F / k(x)`:

* `R_x` is a Dedekind domain with fraction field `F`, and a finitely generated `k`-algebra;
* its functions are exactly those whose poles are among the poles of `x`, that is, `R_x` is the
  holomorphy ring of the places at which `x` is regular;
* hence its finite chart consists of the places at which `x` has no pole, and those places are in
  bijection with the height one primes of `R_x`.

The places missing from the finite chart are the poles of `x`, of which there are finitely many
(`TauCeti.Place.finite_setOf_ord_neg`).

* `TauCeti.isDedekindDomain_integralClosure_adjoin` and
  `TauCeti.isFractionRing_integralClosure_adjoin`: `R_x` is a Dedekind domain, with fraction field
  `F` when `x` is transcendental over `k` (for algebraic `x` it is the constant field).
* `TauCeti.isDedekindDomain_holomorphyRing_setOf_mem` and
  `TauCeti.finiteType_holomorphyRing_setOf_mem`: for every `x`, the holomorphy ring of the places
  at which `x` is regular, which is `R_x`, is a Dedekind domain and a finitely generated
  `k`-algebra. It is the affine model of `F` over `k[x]` when `x` is transcendental over `k`, and
  collapses to the constant field `algebraicClosure k F` when `x` is algebraic. This is the form in
  which it is a chart of the scheme of `F` in `TauCeti/AlgebraicGeometry/Curves/TwoChartModel/`.
* `TauCeti.isDedekindDomain_holomorphyRing_compl` and `TauCeti.finiteType_holomorphyRing_compl`:
  the ring of functions regular outside a finite set `T` of places is a finitely generated
  Dedekind domain, since it is the holomorphy ring of a function `x` whose pole set is `T`
  (`TauCeti.exists_setOf_mem_integers_eq_compl`).
* `TauCeti.restrictScalars_integralClosure_adjoin_eq_holomorphyRing` and
  `TauCeti.mem_integralClosure_adjoin_iff`: a function lies in `R_x` exactly when it is regular at
  every place at which `x` is regular.
* `TauCeti.isIntegral_map_holomorphyRing_setOf_mem`: a ring map out of `R_x` that sends the
  constants and `x` to integral elements sends all of `R_x` to integral elements.
* `TauCeti.Place.forall_algebraMap_mem_integers_integralClosure_adjoin_iff`: a place is finite on
  `R_x` exactly when `x` has no pole there.
* `TauCeti.integralClosureAdjoinHeightOneSpectrumEquiv`: the places at which `x` has no pole are in
  bijection with the height one primes of `R_x`.

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.2.
-/

public section

open IsDedekindDomain

open scoped _root_.IntermediateField

namespace TauCeti

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

/-! ### The finite chart of `R_x` -/

namespace Place

/-- **The finite chart of `R_x`**: a place `P` is finite on the integral closure of `k[x]` in `F`
exactly when `x` has no pole at `P`. -/
@[simp]
theorem forall_algebraMap_mem_integers_integralClosure_adjoin_iff (P : Place k F) {x : F} :
    (∀ a ∈ integralClosure (Algebra.adjoin k {x}) F, P.valuation a ≤ 1) ↔
      x ∈ P.integers :=
  ⟨fun h ↦ by
      rw [P.mem_integers_iff]
      exact h x ((integralClosure (Algebra.adjoin k {x}) F).algebraMap_mem
        ⟨x, Algebra.self_mem_adjoin_singleton k x⟩),
    fun hx a ha ↦ by
      rw [← P.mem_integers_iff]
      exact P.mem_integers_of_isIntegral_adjoin hx ha⟩

end Place

/-! ### `R_x` as a holomorphy ring -/

/-- **`R_x` is the holomorphy ring of the places at which `x` is regular** (Stichtenoth,
Section III.2): the integral closure of `k[x]` in `F` consists of the functions of `F` that are
regular wherever `x` is. This is Stichtenoth's Theorem 3.2.6 for `k[x]`, whose functions are all
regular at a place exactly when `x` is. -/
theorem restrictScalars_integralClosure_adjoin_eq_holomorphyRing (hF : IsFunctionField k F)
    (x : F) :
    (integralClosure (Algebra.adjoin k {x}) F).restrictScalars k =
      holomorphyRing {P : Place k F | x ∈ P.integers} := by
  rw [restrictScalars_integralClosure_eq_holomorphyRing hF]
  congr 1
  ext P
  exact P.adjoin_le_integers_iff

/-! ### `R_x` is an affine model -/

section Model

variable {x : F}

open _root_.IntermediateField.algebraAdjoinAdjoin

/-- **`R_x` is a Dedekind domain**: the integral closure of `k[x]` in an algebraic function field
`F`. No separability of `F / k(x)` is assumed. For `x` algebraic over `k` it is the constant field
of `F`, a field. -/
theorem isDedekindDomain_integralClosure_adjoin (hF : IsFunctionField k F) (x : F) :
    IsDedekindDomain (integralClosure (Algebra.adjoin k {x}) F) := by
  by_cases hx : IsAlgebraic k x
  · have h := restrictScalars_integralClosure_adjoin_eq_holomorphyRing hF x
    rw [Place.setOf_mem_integers_eq_univ_of_isAlgebraic hx, holomorphyRing_univ hF] at h
    -- restricting scalars, and passing from an intermediate field to its subalgebra, keep the
    -- carrier and the ring structure
    have : IsDedekindDomain ((integralClosure (Algebra.adjoin k {x}) F).restrictScalars k) := by
      rw [h]
      exact inferInstanceAs (IsDedekindDomain (algebraicClosure k F))
    exact this
  · have : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
    -- `k[x] ≅ k[X]` is a principal ideal domain, hence Dedekind.
    have : IsPrincipalIdealRing (Algebra.adjoin k {x}) :=
      .of_surjective _ (Polynomial.algEquivOfTranscendental k x hx).surjective
    exact integralClosure.isDedekindDomain _ k⟮x⟯ F

/-- **`F` is the field of fractions of `R_x`**, for `x ∈ F` transcendental over `k` in an
algebraic function field `F`. -/
theorem isFractionRing_integralClosure_adjoin (hF : IsFunctionField k F)
    (hx : Transcendental k x) : IsFractionRing (integralClosure (Algebra.adjoin k {x}) F) F := by
  have : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  exact integralClosure.isFractionRing_of_finite_extension k⟮x⟯ F

end Model

/-! ### Functions regular outside a finite set of places -/

/-! ### Places and height one primes of `R_x` -/

section HeightOneSpectrum

variable (x : F) [IsDedekindDomain (integralClosure (Algebra.adjoin k {x}) F)]
  [IsFractionRing (integralClosure (Algebra.adjoin k {x}) F) F]

end HeightOneSpectrum

end TauCeti
