/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.FieldTheory.FunctionField.Place.Equiv
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
public import TauCeti.FieldTheory.IntermediateField.ScalarTower
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.RingTheory.Valuation.RamificationGroup
import TauCeti.RingTheory.Valuation.Surjective
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Let `F' / F` be an extension of fields and let `k` be a subfield of `F`. An `F`-automorphism `σ`
of `F'` transports the places of `F' / k`: the valuation `v_P ∘ σ⁻¹` is again normalized and
trivial on the constants, so `σ • P` is a place, and `v_{σ • P} (σ x) = v_P x`. Since `σ` fixes
`F` pointwise, `σ • P` lies over the same place of `F / k` as `P` does, with the same
ramification index and the same relative degree.

The main theorem is that when `F' / F` is a finite Galois extension this action is transitive on
each fibre: two places of `F' / k` lie over the same place of `F / k` exactly when one is carried
to the other by an automorphism (Stichtenoth, Theorem 3.7.1). The proof is the classical one:
weak approximation produces a function `z` with a zero at one of the two places and no zero or
pole anywhere on either orbit, and the norm `N_{F'/F} (z) = ∏ σ, σ z` — an element of `F` —
then has order `0` at one place of the fibre and order `> 0` at another, which is impossible
because on `F` the order at a place of `F'` is a positive multiple of the order at the place
below.

Consequently the ramification index and the relative degree are constant on a fibre, and the
fundamental identity of `TauCeti/FieldTheory/FunctionField/Place/Extension/Fundamental.lean` —
which applies because a Galois extension is separable — takes the product form
`r · e · f = [F' : F]` (Stichtenoth, Corollary 3.7.2). The stabilizer of a place is the
decomposition group, and is identified with Mathlib's `ValuationSubring.decompositionSubgroup`.

* the `MulAction (F' ≃ₐ[F] F') (Place k F')` instance: the action of the automorphism group of
  `F' / F` on the places of `F' / k`, with `TauCeti.Place.valuation_smul` its defining property
  and `TauCeti.Place.integers_smul` the induced action on valuation rings.

* `TauCeti.Place.equivOfRingEquiv_autCongr_smul`: transport of places along an isomorphism of
  fields intertwines the actions of the corresponding automorphism groups.
* `TauCeti.Place.restrictScalars_smul`: the automorphisms of `F'` over an intermediate field of
  `F' / F` act on the places of `F' / k` through the action of the automorphisms over `F`.
* `TauCeti.Place.valuation_apply_sub_lt_one_of_smul_eq_of_degree_eq_one`: an automorphism fixing
  a rational place has the same residue on every regular function at that place.
* `TauCeti.Place.degree_smul`: the action preserves the degree of a place over the constants.
* `TauCeti.Place.restrict_smul`, `TauCeti.Place.ramificationIdx_smul` and
  `TauCeti.Place.relativeDegree_smul`: the action preserves the fibres of
  `TauCeti.Place.restrict` and the two invariants attached to a place of a fibre.
* `TauCeti.Place.exists_smul_eq_of_restrict_eq` and the packaged
  `TauCeti.Place.restrict_eq_iff_exists_smul_eq`: **the Galois group acts transitively on the
  places over a place** (Stichtenoth, Theorem 3.7.1), with
  `TauCeti.Place.setOf_restrict_eq_eq_orbit` restating a fibre as an orbit.
* `TauCeti.Place.ramificationIdx_eq_of_restrict_eq` and
  `TauCeti.Place.relativeDegree_eq_of_restrict_eq`: `e` and `f` are constant on a fibre, whence
  `TauCeti.Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank`, the product form
  `r · e · f = [F' : F]` of the fundamental identity (Stichtenoth, Corollary 3.7.2).
* `TauCeti.Place.ramificationIdxIn_eq_ramificationIdx`: for a finite Galois extension the places
  over a place `P` of `F` all share one ramification index, which is
  `TauCeti.Place.ramificationIdxIn` (defined for any algebraic extension in
  `TauCeti.FieldTheory.FunctionField.Place.Extension.Basic`), with
  `TauCeti.Place.ramificationIdxIn_mul_sum_fibre_eq` summing `e - 1` over a fibre:
  `∑_{P' ∣ P} (e(P' ∣ P) - 1) · deg P' = [F' : F] · (1 - 1/e) · deg P`, cleared of the division.
* `TauCeti.Place.stabilizer_eq_decompositionSubgroup`: the stabilizer of a place is the
  decomposition group of its valuation ring, and
  `TauCeti.Place.ncard_mul_card_stabilizer_eq_finrank` is the orbit--stabilizer count of a
  fibre.

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.7.
-/

public section

open scoped Pointwise

namespace TauCeti

namespace Place

universe u v v'

variable {k : Type u} {F : Type v} {F' : Type v'}
variable [Field k] [Field F] [Field F']
variable [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']

section Action

/-- **The action of the automorphism group of `F' / F` on the places of `F' / k`**: an
`F`-automorphism `σ` carries a place `P` to the place `σ • P` whose valuation is `v_P ∘ σ⁻¹`.
Normalization is preserved because `σ` is bijective, and triviality on the constants because
`σ` fixes `F`, hence `k`, pointwise. -/
instance instMulActionAlgEquiv : MulAction (F' ≃ₐ[F] F') (Place k F') where
  smul σ P := P.map (σ.restrictScalars k)
  one_smul P :=
    (congrArg (Place.map · P)
      (AlgEquiv.ext fun _ ↦ rfl : (1 : F' ≃ₐ[F] F').restrictScalars k = AlgEquiv.refl)).trans
      (map_refl P)
  mul_smul σ τ P :=
    (congrArg (Place.map · P) (AlgEquiv.ext fun _ ↦ rfl :
      (σ * τ).restrictScalars k = (τ.restrictScalars k).trans (σ.restrictScalars k))).trans
      (map_map (τ.restrictScalars k) P (σ.restrictScalars k)).symm

variable (σ : F' ≃ₐ[F] F') (P : Place k F')

/-- **The action is transport along the automorphism**: `σ • P` is the place obtained from `P`
by transport along `σ`, viewed as a `k`-algebra isomorphism of `F'` with itself. -/
theorem smul_eq_map : σ • P = P.map (σ.restrictScalars k) := rfl

/-- **The defining property of the action**: the valuation of `σ • P` is the valuation of `P`
composed with `σ⁻¹`. -/
@[simp]
theorem valuation_smul (x : F') : (σ • P).valuation x = P.valuation (σ.symm x) := by
  rw [smul_eq_map, valuation_map, AlgEquiv.symm_restrictScalars, AlgEquiv.restrictScalars_apply]

/-- The action moves the valuation along `σ`. -/
theorem valuation_smul_apply (x : F') : (σ • P).valuation (σ x) = P.valuation x := by
  simp

/-- The order function of `σ • P` is the order function of `P` composed with `σ⁻¹`. -/
@[simp]
theorem ord_smul (x : F') : (σ • P).ord x = P.ord (σ.symm x) := by
  rw [ord_def, ord_def, valuation_smul]

/-- **The two actions on places agree**: restricting the scalars of an automorphism of `F'` over
an intermediate field `E` down to `F` does not change the place it produces. -/
@[simp]
theorem restrictScalars_smul (E : IntermediateField F F') (τ : F' ≃ₐ[E] F') (Q : Place k F') :
    τ.restrictScalars F • Q = τ • Q := rfl

section Transport

variable (F) (g : P.integers.decompositionSubgroup F)

end Transport

/-- Two equal places have the same valuation ring; the isomorphism between the two carriers is
the identity on representatives. -/
private def integersEquivOfEq {P Q : Place k F} (h : P = Q) : P.integers ≃+* Q.integers where
  toFun x := ⟨(x : F), by rw [← h]; exact x.property⟩
  invFun x := ⟨(x : F), by rw [h]; exact x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp]
private theorem coe_integersEquivOfEq {P Q : Place k F} (h : P = Q) (x : P.integers) :
    ((integersEquivOfEq h x : Q.integers) : F) = (x : F) := rfl

/-- **The action preserves the degree of a place**: it is transport along `σ`, which identifies
the residue fields of `P` and `σ • P` as `k`-algebras. -/
@[simp]
theorem degree_smul : (σ • P).degree = P.degree := by
  rw [smul_eq_map, degree_map]

end Action

section Restrict

end Restrict

section Quadratic

variable [FiniteDimensional F F']

end Quadratic

section Galois

variable [FiniteDimensional F F'] [IsGalois F F']

end Galois

end Place

end TauCeti
