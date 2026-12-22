/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.GeometricDegree
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic


/-!
Let `F' / F` be an algebraic extension with compatible constant fields `k ⊆ k'`, and suppose
that each place of `F / k` has only finitely many places of `F' / k'` above it. This includes
finite extensions and algebraic constant field extensions, even infinite ones. The **conorm**

`Con(P) = ∑_{P' ∣ P} e(P' ∣ P) · P'`

therefore extends by additivity to a homomorphism `Con : Divisor k F →+ Divisor k' F'` of divisor
groups.  Equivalently — and this is the definition used here, because it makes the coefficient
formula definitional — the coefficient of `Con D` at `P'` is `e(P' ∣ P) · D(P)` for the place
`P = P'.restrict k F` below `P'`.

The conorm carries the divisor of a function `z` to the divisor of its image in `F'`, because on
`F` the order function at `P'` is `e(P' ∣ P)` times the order function at `P`.  Hence it descends
to a homomorphism of divisor class groups.

The degree identity `[k' : k] · deg (Con D) = [F' : F] · deg D` is proved here from the
fundamental identity `∑_{P' ∣ P} e(P' ∣ P) f(P' ∣ P) = [F' : F]`.  It therefore holds without a
separability hypothesis when `F / k` is an algebraic function field; a second form assumes
separability of `F' / F` and does not require the function-field hypothesis.  The identity is
stated cross-multiplied, since the divisibility `[k' : k] ∣ [F' : F]` that turns it into
`deg (Con D) = n(F'/F) · deg D` needs `F` and `k'` to be linearly disjoint over `k`; under that
hypothesis the divided form is `degree_conorm`, with `n(F'/F)` the geometric degree of the
extension.

* `TauCeti.Divisor.conorm`: the conorm homomorphism `Con : Divisor k F →+ Divisor k' F'`
  (Stichtenoth, Definition 3.1.8).
* `TauCeti.Divisor.conormClassGroup`: the induced homomorphism `Cl(F) →+ Cl(F')` of divisor class
  groups (Stichtenoth, Proposition 3.1.9).

* `TauCeti.Divisor.coeff_conorm`: the defining coefficient formula.
* `TauCeti.Divisor.conorm_ofPoint`: the conorm of a place is `∑_{P' ∣ P} e(P' ∣ P) · P'`, the form
  in which Stichtenoth defines it.
* `TauCeti.Divisor.conorm_conorm`: the conorm is transitive in a tower of extensions
  (Stichtenoth, Definition 3.1.8).
* `TauCeti.Divisor.conorm_principal`: the conorm of `div z` is the divisor of the image of `z`
  (Stichtenoth, Proposition 3.1.9).
* `TauCeti.Divisor.conorm_zeros` and `TauCeti.Divisor.conorm_poles`: the conorm of the zero and
  pole divisors of `z` are those of the image of `z`.
* `TauCeti.Divisor.conorm_injective`: the conorm is injective.
* `TauCeti.Divisor.exists_le_conorm`: every divisor of `F' / k'` is bounded above by a conorm.
* `TauCeti.Divisor.finrank_mul_degree_conorm`: **the degree of a conorm**,
  `[k' : k] · deg (Con D) = [F' : F] · deg D` for an algebraic function field, without a
  separability hypothesis (Stichtenoth, Corollary 3.1.14).
* `TauCeti.Divisor.finrank_mul_degree_conorm_of_isSeparable`: the same identity for an arbitrary
  lower field when `F' / F` is separable.
* `TauCeti.Divisor.degree_conorm`: the same identity divided through by `[k' : k]`, for `F` and
  `k'` linearly disjoint over `k`: `deg (Con D) = n(F'/F) · deg D` (Stichtenoth,
  Corollary 3.6.4).
* `TauCeti.Divisor.degree_conorm_of_finrank_eq_finrank`: `deg (Con D) = deg D` when `F' = F · k'`
  and `[F' : F] = [k' : k]`.
* `TauCeti.Divisor.degree_conorm_of_finrank_eq_one`: `deg (Con D) = [F' : F] · deg D` when the
  constant field does not grow, read straight off the cross-multiplied identity.

The upper field `F' / k'` is an explicit argument of `conorm`, and the lower field `F / k` is
implicit, because a divisor of `F / k` determines the latter but not the former.  This is the
opposite convention to `TauCeti.Place.restrict`, and for the same reason: there the argument
determines the upper field and the lower one has to be supplied.

Finiteness is expressed by `Finite` instances on the restriction fibres. For finite extensions
these are supplied by `TauCeti.Place.finite_restrict_eq`. For an algebraic constant extension,
`TauCeti.Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top` supplies them locally.
The degree identities below assume finite field extensions.

The conorm is built from its coefficients through `Finsupp.ofSupportFinite` rather than as the
formal sum `∑_P D(P) · Con(P)`.  The coefficient formula is then definitional and additivity is
immediate, whereas the sum form needs the fibres to be disjoint before either can be read off;
`TauCeti.Divisor.conorm_ofPoint` recovers the sum form at a single place.

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Sections III.1 and III.6.  The conorm and its cross-multiplied degree identity are III.1
  (Definition 3.1.8, Proposition 3.1.9, Corollary 3.1.14); the quotient-valued degree identity
  `deg (Con A) = [F' : F·k'] · deg A` is Corollary 3.6.4.
-/

public section

namespace TauCeti

open AlgebraicGeometry

namespace Divisor

section Extension

universe u u' v v'

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field k'] [Field F] [Field F']
variable [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']

variable (k' F')

section FiniteFibres

variable [Algebra.IsIntegral F F']
  [hfinite : ∀ P : Place k F, Finite {P' : Place k' F' // P'.restrict k F = P}]

/-- The candidate coefficient family of the conorm is finitely supported: a place contributing to
it lies over a place in the support of `D`, and each of those has only finitely many places above
it. -/
private theorem finite_support_conormCoeff (D : Divisor k F) :
    (Function.support fun P' : Place k' F' ↦
      (Place.ramificationIdx F P' : ℤ) * D.coeff (P'.restrict k F)).Finite := by
  refine Set.Finite.subset (D.support.finite_toSet.biUnion
    fun P _ ↦ @Set.toFinite _ {P' : Place k' F' | P'.restrict k F = P} (hfinite P)) fun P' hP' ↦ ?_
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hP'
  exact Set.mem_biUnion (Finset.mem_coe.mpr (WeilDivisor.mem_support_iff.mpr hP'.2)) rfl

/-- **The conorm of a divisor** along an algebraic extension with finite restriction fibres
(Stichtenoth, Definition 3.1.8): the divisor whose coefficient at a place `P'` is `e(P' ∣ P)` times
the coefficient of `D` at the place `P` that `P'` lies over.  On a single place it is the formal
sum `∑_{P' ∣ P} e(P' ∣ P) · P'`; see `TauCeti.Divisor.conorm_ofPoint`. -/
noncomputable def conorm : Divisor k F →+ Divisor k' F' where
  toFun D := Finsupp.ofSupportFinite
    (fun P' : Place k' F' ↦ (Place.ramificationIdx F P' : ℤ) * D.coeff (P'.restrict k F))
    (finite_support_conormCoeff k' F' D)
  map_zero' := by
    refine Finsupp.ext fun P' ↦ ?_
    rw [Finsupp.ofSupportFinite_coe]
    simp
  map_add' D E := by
    refine Finsupp.ext fun P' ↦ ?_
    rw [Finsupp.add_apply, Finsupp.ofSupportFinite_coe, Finsupp.ofSupportFinite_coe,
      Finsupp.ofSupportFinite_coe]
    simp [mul_add]

/-- **The defining coefficient formula of the conorm**: the coefficient of `Con D` at a place `P'`
of `F' / k'` is `e(P' ∣ P)` times the coefficient of `D` at the place `P` below it. -/
@[simp]
theorem coeff_conorm (D : Divisor k F) (P' : Place k' F') :
    (conorm k' F' D).coeff P' = Place.ramificationIdx F P' * D.coeff (P'.restrict k F) := (rfl)

/-- **The conorm of a place** (Stichtenoth, Definition 3.1.8): `Con P = ∑_{P' ∣ P} e(P' ∣ P) · P'`,
the divisor supported on the finitely many places of `F' / k'` lying over `P` with the
ramification indices as multiplicities.  Its expansion as a sum of point divisors is
`TauCeti.AlgebraicGeometry.WeilDivisor.ofFinsetWithMultiplicity_eq_sum`. -/
theorem conorm_ofPoint (P : Place k F) :
    conorm k' F' (WeilDivisor.ofPoint P) =
      WeilDivisor.ofFinsetWithMultiplicity
        (@Set.toFinite _ {P' : Place k' F' | P'.restrict k F = P} (hfinite P)).toFinset
        (Place.ramificationIdx F) := by
  classical
  refine WeilDivisor.ext fun Q ↦ ?_
  rw [coeff_conorm, WeilDivisor.coeff_ofFinsetWithMultiplicity]
  rcases eq_or_ne (Q.restrict k F) P with h | h
  · simp [h]
  · simp [h, WeilDivisor.coeff_ofPoint_of_ne h]

/-- **The conorm is injective**: every place of `F / k` is the restriction of a place of `F' / k'`,
and the ramification indices are nonzero. -/
theorem conorm_injective [Algebra.IsIntegral k k'] (hF' : IsFunctionField k' F') :
    Function.Injective (conorm k' F' : Divisor k F → Divisor k' F') := by
  intro D E h
  refine WeilDivisor.ext fun P ↦ ?_
  obtain ⟨P', rfl⟩ := Place.restrict_surjective (k := k) (F := F) hF' P
  have hP' := congrArg (fun C ↦ C.coeff P') h
  simp only [coeff_conorm] at hP'
  have he : (Place.ramificationIdx F P' : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Place.ramificationIdx_pos F P').ne'
  exact mul_left_cancel₀ he hP'

end FiniteFibres

/-! ### The degree of a conorm -/

section Degree

variable [FiniteDimensional F F']

/-- The degree of the conorm of a place: `[k' : k] · deg (Con P) = [F' : F] · deg P`.  The
fundamental identity sums the products `e(P' ∣ P) · f(P' ∣ P)` over the fibre, and
`TauCeti.Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict` turns each residue degree
`f(P' ∣ P)` into the ratio of the degrees of `P'` and `P`.  This is the case from which the
general identity follows by additivity. -/
private theorem finrank_mul_degree_conorm_ofPoint (P : Place k F)
    (hfund : ∑ P' ∈
      (Place.finite_setOf_restrict_eq (k' := k') (F' := F') k F P).toFinset,
        Place.ramificationIdx F P' * Place.relativeDegree k F P' = Module.finrank F F') :
    (Module.finrank k k' : ℤ) * degree (conorm k' F' (WeilDivisor.ofPoint P)) =
      (Module.finrank F F' : ℤ) * P.degree := by
  classical
  set s := (Place.finite_setOf_restrict_eq (k' := k') (F' := F') k F P).toFinset with hsdef
  have hs : ∀ P' : Place k' F', P' ∈ s ↔ P'.restrict k F = P := fun _ ↦ Set.Finite.mem_toFinset _
  have hdeg : degree (conorm k' F' (WeilDivisor.ofPoint P)) =
      ∑ P' ∈ s, (Place.ramificationIdx F P' : ℤ) * P'.degree := by
    rw [conorm_ofPoint, ← hsdef, WeilDivisor.ofFinsetWithMultiplicity_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun P' _ ↦ by rw [degree_zsmul, degree_ofPoint]
  have hterm : ∀ P' ∈ s,
      (Module.finrank k k' : ℤ) * ((Place.ramificationIdx F P' : ℤ) * P'.degree) =
        ((Place.ramificationIdx F P' * Place.relativeDegree k F P' : ℕ) : ℤ) * P.degree := by
    intro P' hP'
    have hrel := Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict k F P'
    rw [(hs P').mp hP'] at hrel
    have hrel' : (Module.finrank k k' : ℤ) * (P'.degree : ℤ) =
        (Place.relativeDegree k F P' : ℤ) * (P.degree : ℤ) := by exact_mod_cast hrel
    push_cast
    linear_combination (Place.ramificationIdx F P' : ℤ) * hrel'
  rw [hdeg, Finset.mul_sum, Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum, hfund]

private theorem finrank_mul_degree_conorm_of_fundamental_identity
    (hfund : ∀ P : Place k F, ∑ P' ∈
      (Place.finite_setOf_restrict_eq (k' := k') (F' := F') k F P).toFinset,
        Place.ramificationIdx F P' * Place.relativeDegree k F P' = Module.finrank F F')
    (D : Divisor k F) :
    (Module.finrank k k' : ℤ) * degree (conorm k' F' D) = (Module.finrank F F' : ℤ) * degree D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => simp only [map_add, mul_add, hD, hE]
  | single P n =>
    rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, degree_zsmul, degree_zsmul,
      degree_ofPoint]
    linear_combination (n : ℤ) * finrank_mul_degree_conorm_ofPoint k' F' P (hfund P)

variable [Algebra.IsIntegral k k']

/-- **The degree of a conorm, cross-multiplied** (Stichtenoth, Corollary 3.1.14): for an
algebraic function field `F / k` and any finite extension `F' / F`,
`[k' : k] · deg (Con D) = [F' : F] · deg D`.  No separability or perfectness hypothesis is
required.

Nothing here is divided, so no divisibility is presupposed; dividing through by `[k' : k]` needs
`TauCeti.finrank_dvd_finrank_of_finrank_constantCompositum_eq`, and the divided identity is
`TauCeti.Divisor.degree_conorm`.  If `F' / F` is separable, the identity holds without assuming
that `F / k` is a function field; see
`TauCeti.Divisor.finrank_mul_degree_conorm_of_isSeparable`. -/
theorem finrank_mul_degree_conorm (hF : IsFunctionField k F) (D : Divisor k F) :
    (Module.finrank k k' : ℤ) * degree (conorm k' F' D) = (Module.finrank F F' : ℤ) * degree D := by
  apply finrank_mul_degree_conorm_of_fundamental_identity k' F'
  exact fun P ↦ Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
    k F hF P fun _ ↦ Set.Finite.mem_toFinset _

end Degree

section FiniteFibres

variable [Algebra.IsIntegral F F']
  [hfinite : ∀ P : Place k F, Finite {P' : Place k' F' // P'.restrict k F = P}]

/-! ### Principal divisors and divisor classes -/

/-- **The conorm of a principal divisor is principal** (Stichtenoth, Proposition 3.1.9): the conorm
of `div z` is the divisor of the image of `z` in `F'`. -/
theorem conorm_principal (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') (z : Fˣ) :
    conorm k' F' (principal hF z) =
      principal hF' (Units.map (algebraMap F F' : F →* F') z) := by
  refine WeilDivisor.ext fun P' ↦ ?_
  have hz : ((Units.map (algebraMap F F' : F →* F') z : F'ˣ) : F') = algebraMap F F' (z : F) := by
    simp
  rw [coeff_conorm, coeff_principal, coeff_principal, hz,
    Place.ord_algebraMap_restrict k F P' (z : F)]

end FiniteFibres

end Extension

section Tower

universe u₀ u₁ u₂ v₀ v₁ v₂

variable {k₀ : Type u₀} {k₁ : Type u₁} {k₂ : Type u₂}
variable {F₀ : Type v₀} {F₁ : Type v₁} {F₂ : Type v₂}
variable [Field k₀] [Field k₁] [Field k₂] [Field F₀] [Field F₁] [Field F₂]
variable [Algebra k₀ k₁] [Algebra k₁ k₂] [Algebra k₀ k₂]
variable [Algebra F₀ F₁] [Algebra F₁ F₂] [Algebra F₀ F₂] [IsScalarTower F₀ F₁ F₂]
variable [Algebra k₀ F₀] [Algebra k₁ F₁] [Algebra k₂ F₂]
variable [Algebra k₀ F₁] [Algebra k₁ F₂] [Algebra k₀ F₂]
variable [IsScalarTower k₀ k₁ F₁] [IsScalarTower k₁ k₂ F₂]
variable [IsScalarTower k₀ F₀ F₁] [IsScalarTower k₁ F₁ F₂]
variable [IsScalarTower k₀ k₂ F₂] [IsScalarTower k₀ F₀ F₂]
variable [Algebra.IsIntegral F₀ F₁] [Algebra.IsIntegral F₁ F₂]
variable [hfinite₀ : ∀ P : Place k₀ F₀, Finite {P' : Place k₁ F₁ // P'.restrict k₀ F₀ = P}]
variable [hfinite₁ : ∀ P : Place k₁ F₁, Finite {P' : Place k₂ F₂ // P'.restrict k₁ F₁ = P}]

variable (k₁ F₁ k₂ F₂)

/-- **The conorm is transitive in a tower** (Stichtenoth, Definition 3.1.8): the conorm from
`F₀ / k₀` to `F₂ / k₂` factors through `F₁ / k₁`.  This is the divisor form of the
multiplicativity of the ramification indices in a tower.

Only integrality and finite restriction fibres are assumed for the adjacent extensions.
For the direct conorm, integrality follows by transitivity, and each restriction fibre is a
finite union of the fibres over the intermediate places. These instances are supplied in the
statement. -/
@[simp]
theorem conorm_conorm (D : Divisor k₀ F₀) :
    haveI : Algebra.IsIntegral F₀ F₂ := Algebra.IsIntegral.trans F₁
    haveI (P : Place k₀ F₀) : Finite {P' : Place k₂ F₂ // P'.restrict k₀ F₀ = P} := by
      have hfinite := (@Set.toFinite _ {Q : Place k₁ F₁ | Q.restrict k₀ F₀ = P}
        (hfinite₀ P)).preimage' (f := fun Q : Place k₂ F₂ ↦ Q.restrict k₁ F₁)
          (fun Q _ ↦ @Set.toFinite _ {Q' : Place k₂ F₂ | Q'.restrict k₁ F₁ = Q} (hfinite₁ Q))
      simp only [Set.preimage_ofPred_eq, Place.restrict_restrict] at hfinite
      exact hfinite.to_subtype
    conorm k₂ F₂ (conorm k₁ F₁ D) = conorm k₂ F₂ D := by
  have : Algebra.IsIntegral F₀ F₂ := Algebra.IsIntegral.trans F₁
  refine WeilDivisor.ext fun P ↦ ?_
  have hres : (P.restrict k₁ F₁).restrict k₀ F₀ = P.restrict k₀ F₀ := Place.restrict_restrict P
  rw [coeff_conorm, coeff_conorm, coeff_conorm, hres,
    Place.ramificationIdx_restrict_mul (k₁ := k₁) (F₀ := F₀) (F₁ := F₁) P]
  push_cast
  ring

end Tower

end Divisor

end TauCeti

end
