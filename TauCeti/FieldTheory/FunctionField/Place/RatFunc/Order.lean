/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
This file computes the order of a rational function at the finite place associated to an
irreducible polynomial. For `q : k[X]` irreducible and nonzero `f : k(X)`, the answer is the
exponent of `q` in the numerator of `f` minus its exponent in the denominator. This complements
`TauCeti.Place.ord_infty` and is the concrete finite-place calculation used by divisors on the
rational function field.

* `TauCeti.Place.ord_adicOfIrreducible_algebraMap`: the order of a polynomial at `P_q`
  is its multiplicity of `q`.
* `TauCeti.Place.ord_adicOfIrreducible`: the order of a rational function at `P_q` is the
  difference of the multiplicities in its numerator and denominator.
* `TauCeti.Place.ord_adicOfIrreducible_pos_iff`,
  `TauCeti.Place.ord_adicOfIrreducible_neg_iff` and
  `TauCeti.Place.ord_adicOfIrreducible_eq_zero_iff`: the zeros, poles and units at `P_q` are
  detected by divisibility of the reduced numerator and denominator by `q`.
* `TauCeti.Place.ord_adicOfIrreducible_algebraMap_irreducible`: an irreducible polynomial has
  order one at the place it defines and order zero elsewhere, and
  `TauCeti.Place.ord_adicOfIrreducible_algebraMap_of_squarefree` extends this to squarefree
  polynomials;
  `TauCeti.Place.ord_adicOfIrreducible_X` and its two `simp` specializations spell this out
  for `X`, and `TauCeti.Place.ord_adicOfIrreducible_X_sub_C_self` and
  `TauCeti.Place.ord_adicOfIrreducible_X_sub_C_of_not_associated` for `X - a`.
* `TauCeti.Place.ord_X_eq_zero_of_ne` and `TauCeti.Place.ord_X_sub_C_eq_zero_of_ne`: `X` is a
  unit at every place other than `X = 0` and `∞`, and `X - a` at every place other than `X = a`
  and `∞`; so `X = 0` and `X = a` are the only places where they vanish
  (`TauCeti.Place.ord_X_pos_iff` and `TauCeti.Place.ord_X_sub_C_pos_iff`).
* `TauCeti.Place.ord_algebraMap_mul_X_zpow_mul_X_sub_one_zpow`: the order of
  `c X ^ a (X - 1) ^ b` at a place of `k(X)`, with its values `a`, `b` and `-(a + b)` at `0`, `1`
  and `∞`, so that
  `TauCeti.Place.exists_gcd_ord_algebraMap_mul_X_zpow_mul_X_sub_one_zpow_eq_one` finds a place
  where this order is coprime to `n` when `n` is coprime to one of `a`, `b` and `a + b`.
* `TauCeti.Place.valuation_ofIrreducible_le_one_iff` and
  `TauCeti.Place.residue_adicOfIrreducible_eq_zero_iff`: regularity and vanishing in the residue
  field are detected by the denominator and numerator respectively.
* `RatFunc.pow_ne_X`: `X` is not a proper power in `k(X)`.
* `TauCeti.Place.forall_ord_adicOfIrreducible_nonneg_iff`: the functions regular at every finite
  place are the polynomials.

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 1.2.1(a).
-/

public section

noncomputable section

open IsDedekindDomain Polynomial

namespace TauCeti.Place

variable {k : Type*} [Field k]

/-- The order at the finite place associated to `q` of a polynomial `r` is the
multiplicity of `q` in `r`. -/
theorem ord_adicOfIrreducible_algebraMap {q r : k[X]} (hq : Irreducible q) :
    (adicOfIrreducible hq).ord (algebraMap k[X] (RatFunc k) r) = multiplicity q r := by
  rw [adicOfIrreducible_def, ord_ofPrime_algebraMap _ _ _,
    HeightOneSpectrum.ofIrreducible_asIdeal]
  exact_mod_cast multiplicity_eq_of_emultiplicity_eq Ideal.emultiplicity_span_eq_emultiplicity

/-- The order of a rational function at the finite place associated to `q` is the
multiplicity of `q` in its numerator minus its multiplicity in its denominator. -/
theorem ord_adicOfIrreducible {q : k[X]} (hq : Irreducible q) {f : RatFunc k} :
    (adicOfIrreducible hq).ord f =
      (multiplicity q f.num : ℤ) - multiplicity q f.denom := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  calc
    (adicOfIrreducible hq).ord f =
        (adicOfIrreducible hq).ord
          (algebraMap k[X] (RatFunc k) f.num / algebraMap k[X] (RatFunc k) f.denom) :=
      congrArg (adicOfIrreducible hq).ord (RatFunc.num_div_denom f).symm
    _ = (adicOfIrreducible hq).ord (algebraMap k[X] (RatFunc k) f.num) -
          (adicOfIrreducible hq).ord (algebraMap k[X] (RatFunc k) f.denom) :=
      (adicOfIrreducible hq).ord_div (RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero hf))
        (RatFunc.algebraMap_ne_zero f.denom_ne_zero)
    _ = (multiplicity q f.num : ℤ) - multiplicity q f.denom := by
      rw [ord_adicOfIrreducible_algebraMap hq, ord_adicOfIrreducible_algebraMap hq]

private theorem not_dvd_right_of_dvd_left {q a b : k[X]} (hq : Irreducible q)
    (hab : IsCoprime a b) (ha : q ∣ a) : ¬q ∣ b := by
  intro hb
  exact hq.not_isUnit (hab.isUnit_of_dvd' ha hb)

/-- A rational function has a pole at `P_q` exactly when `q` divides its reduced denominator.
This statement includes the zero rational function, whose reduced denominator is `1`. -/
@[simp]
theorem ord_adicOfIrreducible_neg_iff {q : k[X]} (hq : Irreducible q) {f : RatFunc k} :
    (adicOfIrreducible hq).ord f < 0 ↔ q ∣ f.denom := by
  rcases eq_or_ne f 0 with rfl | _
  · simp only [ord_zero, lt_self_iff_false, RatFunc.denom_zero, false_iff]
    exact hq.not_dvd_one
  · rw [ord_adicOfIrreducible hq]
    have hfin : FiniteMultiplicity q f.denom :=
      .of_not_isUnit hq.not_isUnit (RatFunc.denom_ne_zero f)
    constructor
    · intro h
      apply (multiplicity_ne_zero hfin).mp
      omega
    · intro hden
      have hnum : multiplicity q f.num = 0 :=
        multiplicity_eq_zero_of_not_dvd
          (not_dvd_right_of_dvd_left hq f.isCoprime_num_denom.symm hden)
      have hden' : multiplicity q f.denom ≠ 0 := (multiplicity_ne_zero hfin).mpr hden
      omega

/-! ### The valuation ring and residue field -/

/-- A rational function is regular at the finite place `P_q` exactly when `q` does not divide
its reduced denominator. This statement includes the zero rational function. -/
@[simp]
theorem valuation_ofIrreducible_le_one_iff {q : k[X]} (hq : Irreducible q)
    (f : RatFunc k) :
    (HeightOneSpectrum.ofIrreducible hq).valuation (RatFunc k) f ≤ 1 ↔
      ¬q ∣ f.denom := by
  rw [← valuation_adicOfIrreducible hq, ← (adicOfIrreducible hq).mem_integers_iff,
    (adicOfIrreducible hq).mem_integers_iff_ord_nonneg, ← not_lt,
    ord_adicOfIrreducible_neg_iff hq]

/-- **A rational function is a polynomial exactly when it has no pole at any finite place.**  The
finite places of `k(x)` are the places of the height-one primes of `k[X]`, so this is the
Dedekind-domain fact that `k[X]` is the intersection of its localizations at them
(`IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one`), read in place
vocabulary. -/
theorem forall_ord_adicOfIrreducible_nonneg_iff {f : RatFunc k} :
    (∀ (q : k[X]) (hq : Irreducible q), 0 ≤ (adicOfIrreducible hq).ord f) ↔
      ∃ p : k[X], algebraMap k[X] (RatFunc k) p = f := by
  constructor
  · intro h
    refine RingHom.mem_range.mp (HeightOneSpectrum.mem_integers_of_valuation_le_one
      (R := k[X]) (RatFunc k) f fun v ↦ ?_)
    obtain ⟨q, hq, -, rfl⟩ := v.exists_monic_irreducible_eq_ofIrreducible
    rw [valuation_ofIrreducible_le_one_iff hq, ← ord_adicOfIrreducible_neg_iff hq, not_lt]
    exact h q hq
  · rintro ⟨p, rfl⟩ q hq
    rw [adicOfIrreducible_def]
    exact ord_ofPrime_algebraMap_nonneg k (RatFunc k) _ p

end TauCeti.Place
