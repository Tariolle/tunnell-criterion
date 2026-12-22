/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.NormDet
import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.GroupTheory.MonoidLocalization.Divisibility
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.PowerBasis
public import TauCeti.RingTheory.Polynomial.RootEnumeration
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Rank
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic


/-!
Mathlib defines `Polynomial.discr f` as the determinant of `f.sylvesterDeriv`, corrected by the
sign `(-1) ^ (n * (n - 1) / 2)` with `n = f.natDegree`. The division-free relation is that the
resultant of `f` and `f.derivative` equals this sign times `f.leadingCoeff * f.discr`
(`Polynomial.resultant_deriv`). What that definition does not say is what the discriminant
measures. This file proves the classical root-product formula

`(∏ i, (X - C (r i))).discr = ∏ i, ∏ j ∈ Ioi i, (r i - r j) ^ 2`

for a family of roots `r : Fin n → R` over an arbitrary commutative ring, together with the
consequences that read the formula: base change, and the criterion for a monic polynomial to be
separable. It also gives the coefficient formula for the discriminant of a monic quartic. The
depressed specialization of that formula is used to compare a quartic with its cubic resolvent.

* `Polynomial.discr_prod_X_sub_C`, `Polynomial.discr_prod_X_sub_C_eq_sq`: the root-product
  formula, in its squared-product form and in the form `discr = δ ^ 2` for the Vandermonde-like
  product `δ = ∏_{i < j} (rᵢ - rⱼ)`. The second is the shape the discriminant test for
  containment in the alternating group is stated with, since a Galois automorphism permutes the
  roots and multiplies `δ` by the sign of that permutation.
* `Polynomial.discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq`: the formula for any
  degree-sized root enumeration, retaining the leading-coefficient factor.
* `Polynomial.Monic.discr_eq_prod_roots_sub_sq`: the same formula for a monic polynomial,
  written against a numbering `r : Fin f.natDegree → L` of its root multiset over an extension.
* `TauCeti.discrSqrt`, `TauCeti.discrSqrt_ne_zero`, `Polynomial.Monic.discrSqrt_sq`: the product
  of the differences of a numbering of the distinct roots, its nonvanishing, and the fact that
  its square is the discriminant for a monic polynomial with such a numbering.
* `TauCeti.algebraMap_discr_eq_leadingCoeff_pow_mul_discrSqrt_sq`: for a degree-sized root
  numbering over a domain, the discriminant is the root-difference square times the indicated
  power of the leading coefficient, with an arbitrary commutative coefficient ring.
* `TauCeti.leadingCoeff_pow_mul_discrSqrt_sq`: the corresponding scaled root-difference product
  is a square root of the discriminant, including degree zero and annihilating base change.
* `Polynomial.Monic.discr_eq_neg_one_pow_mul_resultant_deriv`: for a monic polynomial, the
  discriminant is `(-1) ^ (n * (n - 1) / 2)` times the resultant of `f` and its derivative.
* `Polynomial.Monic.prod_roots_eval_derivative`: the product of the derivative over the root
  multiset, which is the discriminant up to the same sign. This is the shape in which the
  discriminant of a minimal polynomial is a norm. For a non-monic polynomial of positive degree,
  `Polynomial.leadingCoeff_pow_mul_prod_roots_eval_derivative` keeps track of the leading
  coefficient.
* `Polynomial.Monic.discr_mul`: the product formula for discriminants, with the square of the
  resultant as its cross term.
* `Polynomial.discr_prod_of_monic`: the same formula for a finite product of monic polynomials,
  with the pairwise resultants as cross terms.
* `Polynomial.discr_X_pow_sub_C`: the discriminant of a binomial `X ^ n - C a`.
* `TauCeti.discr_X_pow_five_add_C_mul_X_add_C`: the discriminant of `X⁵ + aX + b`.
* `TauCeti.not_isSquare_discr_X_pow_five_sub_C`: the discriminant `3125a⁴` of a pure quintic
  `X ^ 5 - C a` over `ℚ` with `a ≠ 0` is not a square.
* `TauCeti.discr_C_mul`, `TauCeti.isSquare_discr_iff_mem_range`: the scaling law and
  square-root criterion for a not-necessarily-monic polynomial. Scaling holds over an integral
  domain; the square-root criterion uses a base field and a domain containing the roots.
* `Polynomial.discr_map_of_natDegree_eq`, `Polynomial.Monic.discr_map`: base change whenever the
  degree is preserved, with monicity as a convenient sufficient condition.
* `Polynomial.Monic.isUnit_discr_iff`, `Polynomial.Monic.discr_ne_zero_iff`,
  `Polynomial.Monic.discr_ne_zero_iff_separable_map`: a monic polynomial is separable exactly
  when its discriminant is a unit; over a field that reads `discr f ≠ 0`, and over a domain the
  correct statement passes to the fraction field.
* `Polynomial.Monic.squarefree_of_discr_ne_zero`: over a domain, a monic polynomial with nonzero
  discriminant is squarefree.
* `Polynomial.discr_ne_zero_iff`: over a field, a nonzero polynomial that need not be monic is
  separable exactly when its discriminant is nonzero.
* `Multiset.prod_map_prod_map_sub_erase_eq_neg_one_pow_mul_discr`: for a multiset `R` over a
  commutative ring, the discriminant of `∏_{w ∈ R} (X - w)` is up to sign the product
  `∏_{w ∈ R} ∏_{u ∈ R ∖ w} (w - u)` of the differences.
* `Multiset.discr_prod_X_sub_C_ne_zero_iff`: over an integral domain, that discriminant vanishes
  exactly when `R` has a repeated element.
* `Finset.prod_prod_erase_sub_eq_neg_one_pow_mul_discr`: the same product formula for
  `∏_{w ∈ s} (X - g w)`, indexed by a finite set.
* `Squarefree.discr_ne_zero`, `Squarefree.resultant_derivative_ne_zero`: a squarefree polynomial
  over a domain whose polynomials form a decomposition monoid and whose fraction field is perfect
  (such as a GCD domain of characteristic zero) has nonzero discriminant, and nonzero resultant with
  its derivative.
* `Polynomial.separable_map_iff_map_discr_ne_zero`,
  `Polynomial.separable_map_zmod_iff_not_dvd_discr`,
  `Polynomial.Monic.separable_map_zmod_iff_not_dvd_discr`: the same criterion read along a ring
  homomorphism into a field, and its specialization to reduction of an integral polynomial modulo
  a prime not dividing the leading coefficient, in particular of a monic one.
* `Polynomial.Monic.resultant_deriv_eq_zero_iff`: over a field, the resultant of a monic
  polynomial and its derivative vanishes exactly when the polynomial is not separable.
* `Polynomial.discr_eq_discrim_of_degree_eq_two`: the discriminant of a quadratic is Mathlib's
  `discrim` of its coefficients, `b ^ 2 - 4ac`, and
  `Polynomial.Monic.discr_eq_discrim_of_natDegree_eq_two` is its monic case `b ^ 2 - 4c`.
* `Cubic.toPoly_discr`: the two discriminants of a cubic with nonzero leading coefficient agree,
  so that `Cubic.discr` and `Polynomial.discr` may be used interchangeably in degree three.
* `Polynomial.Monic.discr_of_natDegree_eq_four`, `TauCeti.discr_depressedQuartic`: the
  coefficient formula for a monic quartic and its depressed specialization, used to compare
  quartic and resolvent discriminants.
* `Algebra.discr_powerBasis_eq_minpoly_discr`: the algebra discriminant of a power basis agrees
  with the polynomial discriminant of the minimal polynomial of its generator.
The root-product formula is a universal polynomial identity, so it is stated over an arbitrary
commutative ring and proved by base change from `MvPolynomial (Fin n) ℤ`, which is a domain and
over which the roots are the variables themselves.

The separability criterion is *not* a universal identity, and the failure is recorded here:
`Polynomial.not_separable_X_pow_two_sub_one` shows that `X ^ 2 - 1` over `ℤ` has nonzero
discriminant `4` and is not `Polynomial.Separable`. Over a domain the criterion is therefore
formulated after passage to a fraction field.

The sign bookkeeping — folding the off-diagonal product over ordered pairs into a product over
unordered pairs, and evaluating `∑ i, #(Ioi i)` as `n * (n - 1) / 2` — follows the corresponding
step of `Algebra.discr_powerBasis_eq_prod''` in `Mathlib/RingTheory/Discriminant.lean`, and
reuses the same lemma `Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag`. No Mathlib code is
vendored.

* H. Cohen, *A Course in Computational Algebraic Number Theory*, §3.3.2 and §6.3.
* S. Lang, *Algebra*, third edition, Chapter IV, §8.
-/

public section

open Finset Polynomial TauCeti

namespace Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]

namespace Monic

variable {R : Type*} [CommRing R]

/-- For a monic polynomial, the resultant of `f` and `f.derivative`, taken at the degree bounds
`f.natDegree` and `f.natDegree - 1` that the Sylvester matrix of the discriminant uses, is the
discriminant up to the sign `(-1) ^ (n * (n - 1) / 2)`.

This is the monic case of `Polynomial.resultant_deriv`: the leading coefficient of that lemma is
`1`, and its positive-degree hypothesis is unnecessary, the constant polynomial `1` being
covered. -/
theorem resultant_deriv {f : R[X]} (hf : f.Monic) :
    f.resultant f.derivative f.natDegree (f.natDegree - 1) =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr := by
  rcases Nat.eq_zero_or_pos f.natDegree with h | h
  · obtain rfl := eq_one_of_monic_natDegree_zero hf h
    have h1 : (1 : R[X]).discr = 1 := by simpa using discr_C (R := R) 1
    simp [h1]
  · rw [Polynomial.resultant_deriv (natDegree_pos_iff_degree_pos.mp h), hf.leadingCoeff,
      mul_one]

end Monic

end Polynomial

namespace TauCeti

end TauCeti

namespace Polynomial

section Reindex

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Mapping coefficients preserves `sylvesterDeriv` after transporting its degree-dependent
indices. -/
theorem sylvesterDeriv_map {f : R[X]} (φ : R →+* S)
    (hdeg : (f.map φ).natDegree = f.natDegree) :
    Matrix.reindex (finCongr (by rw [hdeg])) (finCongr (by rw [hdeg]))
      (f.map φ).sylvesterDeriv = φ.mapMatrix f.sylvesterDeriv := by
  classical
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, sylvesterDeriv, hdeg]
  by_cases hzero : f.natDegree = 0
  · simp [hzero]
  · simp [hzero, hdeg, Matrix.updateRow_apply, Fin.ext_iff, sylvester, derivative_map,
      Fin.addCases, apply_ite φ]

end Reindex

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Base change of the discriminant along a ring morphism that preserves the degree. -/
theorem discr_map_of_natDegree_eq {f : R[X]} (φ : R →+* S)
    (hdeg : (f.map φ).natDegree = f.natDegree) :
    (f.map φ).discr = φ f.discr := by
  classical
  simp only [discr, hdeg, map_mul, map_pow, map_neg, map_one]
  congr 1
  rw [RingHom.map_det]
  let e : Fin ((f.map φ).natDegree - 1 + (f.map φ).natDegree) ≃
      Fin (f.natDegree - 1 + f.natDegree) := finCongr (by rw [hdeg])
  rw [← Matrix.det_reindex_self e]
  congr 1
  exact sylvesterDeriv_map φ hdeg

section Nonmonic

variable {F : Type*} [CommRing F] [IsDomain F] {f : F[X]}

/-- Over an integral domain, scaling a polynomial of degree `n` by a nonzero constant `a`
scales its discriminant by `a ^ (2 * n - 2)`. -/
theorem _root_.TauCeti.discr_C_mul (a : F) (ha : a ≠ 0) :
    (C a * f).discr = a ^ (2 * f.natDegree - 2) * f.discr := by
  by_cases hdeg : f.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hdeg]
    rw [← C_mul, discr_C]
    simp
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hdeg
  have hpos : 0 < f.degree :=
    natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)
  have hscaleddeg : (C a * f).natDegree = f.natDegree := natDegree_C_mul ha
  have hscaledpos : 0 < (C a * f).degree := by
    rw [degree_C_mul ha]
    exact hpos
  have hfres := resultant_deriv hpos
  have hscaledres := resultant_deriv hscaledpos
  rw [derivative_C_mul, resultant_C_mul_left, resultant_C_mul_right,
    hscaleddeg, hfres, leadingCoeff_mul, leadingCoeff_C] at hscaledres
  apply mul_left_cancel₀ (a := a * f.leadingCoeff)
    (mul_ne_zero ha (leadingCoeff_ne_zero.mpr hf0))
  calc
    a * f.leadingCoeff * (C a * f).discr =
        a ^ (f.natDegree - 1) * a ^ f.natDegree *
          (f.leadingCoeff * f.discr) := by
            apply mul_left_cancel₀ (a := (-1 : F) ^ (f.natDegree * (f.natDegree - 1) / 2))
              (pow_ne_zero _ (by simp))
            simpa only [mul_assoc, mul_left_comm, mul_comm] using hscaledres.symm
    _ = a * f.leadingCoeff *
        (a ^ (2 * f.natDegree - 2) * f.discr) := by
          rw [← pow_add]
          have hn : f.natDegree - 1 + f.natDegree = 1 + (2 * f.natDegree - 2) := by omega
          rw [hn, pow_add, pow_one]
          ring

end Nonmonic

namespace Monic

/-- Base change of the discriminant along a ring morphism, for a monic polynomial. Monicity
ensures that the degree is preserved. -/
@[simp]
theorem discr_map {f : R[X]} (hf : f.Monic) (φ : R →+* S) :
    (f.map φ).discr = φ f.discr := by
  nontriviality S
  exact discr_map_of_natDegree_eq φ (hf.natDegree_map φ)

end Monic

/-! ### The root-product formula -/

/-- For a polynomial of positive degree `n` that splits, the product of the derivative over the
root multiset, scaled by `lc(f) ^ (n - 1)`, is `lc(f)` times the discriminant, up to the sign
`(-1) ^ (n * (n - 1) / 2)`. -/
theorem leadingCoeff_pow_mul_prod_roots_eval_derivative [IsDomain R] {f : R[X]}
    (hf : 0 < f.degree) (hs : f.Splits) :
    f.leadingCoeff ^ (f.natDegree - 1) * (f.roots.map fun a ↦ eval a f.derivative).prod =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff * f.discr := by
  rw [← resultant_eq_prod_eval f f.derivative (f.natDegree - 1) (natDegree_derivative_le f) hs,
    resultant_deriv hf]

namespace Monic

/-- For a monic polynomial that splits, the product of the derivative over the root multiset is
the discriminant, up to the sign `(-1) ^ (n * (n - 1) / 2)`. This is the monic case of
`Polynomial.leadingCoeff_pow_mul_prod_roots_eval_derivative`, where the polynomial `1` of degree
zero is also covered. After base change and identification of the roots with conjugates, this
yields the corresponding norm formula. -/
theorem prod_roots_eval_derivative [IsDomain R] {f : R[X]} (hf : f.Monic)
    (hs : f.Splits) : (f.roots.map fun a ↦ eval a f.derivative).prod =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr := by
  rcases Nat.eq_zero_or_pos f.natDegree with h | h
  · obtain rfl := eq_one_of_monic_natDegree_zero hf h
    simpa using (discr_C (R := R) 1).symm
  · simpa [hf.leadingCoeff] using
      leadingCoeff_pow_mul_prod_roots_eval_derivative (natDegree_pos_iff_degree_pos.mp h) hs

end Monic

/-- The root-product formula over an integral domain, where the resultant of `f` and its
derivative may be evaluated over the roots of `f`. -/
private theorem discr_prod_X_sub_C_of_isDomain [IsDomain R] {n : ℕ} (r : Fin n → R) :
    (∏ i, (X - C (r i))).discr = ∏ i, ∏ j ∈ Ioi i, (r i - r j) ^ 2 := by
  classical
  set f : R[X] := ∏ i, (X - C (r i)) with hfdef
  have hmon : f.Monic := monic_prod_X_sub_C r univ
  have hdeg : f.natDegree = n := by simp [hfdef]
  have hsplits : f.Splits := Splits.prod fun i _ ↦ Splits.X_sub_C (r i)
  -- Rewrite `f` as a product over the multiset of roots, the shape Mathlib's root lemmas take.
  have hfms : f = (Multiset.map (fun a ↦ X - C a) (univ.val.map r)).prod := by
    rw [hfdef, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  have hroots : f.roots = univ.val.map r := by
    rw [hfms, roots_multiset_prod_X_sub_C]
  -- The derivative of `f` at the root `r i` is the product of the other root differences; this
  -- is `Polynomial.eval_multiset_prod_X_sub_C_derivative`, after erasing the index `i` rather
  -- than one occurrence of the value `r i`.
  have hderiv : ∀ i, eval (r i) f.derivative = ∏ j ∈ univ.erase i, (r i - r j) := by
    intro i
    have hmem : r i ∈ univ.val.map r :=
      Multiset.mem_map_of_mem r (Finset.mem_val.mpr (mem_univ i))
    have herase : (univ.val.map r).erase (r i) = (univ.erase i).val.map r := by
      rw [Finset.erase_val]
      conv_lhs => rw [← Multiset.cons_erase (Finset.mem_val.mpr (mem_univ i))]
      rw [Multiset.map_cons, Multiset.erase_cons_head]
    rw [hfms, eval_multiset_prod_X_sub_C_derivative hmem, herase, Finset.prod_eq_multiset_prod,
      Multiset.map_map]
    rfl
  -- Evaluate the derivative of `f` over the roots of `f`.
  have key := hmon.prod_roots_eval_derivative hsplits
  rw [hroots, Multiset.map_map, ← Finset.prod_eq_multiset_prod, eq_comm] at key
  simp only [Function.comp_apply, hderiv, ← Finset.compl_singleton] at key
  -- Fold the off-diagonal product into a product over unordered pairs.
  rw [← Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag fun a b ↦ r b - r a] at key
  have hsign : ∀ i : Fin n, ∀ j ∈ Ioi i, (r i - r j) * (r j - r i) = -1 * (r i - r j) ^ 2 :=
    fun i j _ ↦ by ring
  rw [Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl (hsign i), hdeg] at key
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum] at key
  have hcard : ∑ i : Fin n, #(Ioi i) = n * (n - 1) / 2 := by
    simp only [Fin.card_Ioi, Fin.sum_univ_eq_sum_range fun i ↦ n - 1 - i]
    rw [Finset.sum_range_reflect (fun i ↦ i) n, Finset.sum_range_id]
  rw [hcard] at key
  exact ((isUnit_one.neg.pow (n * (n - 1) / 2)).mul_right_injective key)

/-- **The root-product formula for the discriminant.** The discriminant of a product of linear
factors is the square of the Vandermonde-like product of the differences of the roots. This is a
universal polynomial identity, so it holds over any commutative ring, with the roots repeated
according to multiplicity. -/
theorem discr_prod_X_sub_C {n : ℕ} (r : Fin n → R) :
    (∏ i, (X - C (r i))).discr = ∏ i, ∏ j ∈ Ioi i, (r i - r j) ^ 2 := by
  set φ : MvPolynomial (Fin n) ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) r with hφ
  have hmon : (∏ i, (X - C (MvPolynomial.X i : MvPolynomial (Fin n) ℤ))).Monic :=
    monic_prod_X_sub_C _ _
  have hmap : (∏ i, (X - C (MvPolynomial.X i : MvPolynomial (Fin n) ℤ))).map φ =
      ∏ i, (X - C (r i)) := by
    simp [Polynomial.map_prod, hφ]
  have key := hmon.discr_map φ
  rw [hmap] at key
  rw [key, discr_prod_X_sub_C_of_isDomain]
  simp only [map_prod, map_pow, map_sub, hφ, MvPolynomial.eval₂Hom_X']

section RootEnumeration

variable {R L : Type*} [CommRing R] [CommRing L] [IsDomain L] [Algebra R L] {f : R[X]}

/-- The discriminant is the product of squared root differences, weighted by the leading
coefficient. A degree-sized root enumeration may repeat roots and includes zero and annihilating
base change in degree zero. -/
theorem discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq {r : Fin f.natDegree → L}
    (hr : IsRootEnumeration f r) :
    algebraMap R L f.discr = algebraMap R L f.leadingCoeff ^ (2 * f.natDegree - 2) *
      ∏ i, ∏ j ∈ Ioi i, (r i - r j) ^ 2 := by
  classical
  by_cases hzero : f.map (algebraMap R L) = 0
  · have hfdeg : f.natDegree = 0 := by simpa [hzero] using hr.natDegree_map.symm
    have hdiscr : f.discr = 1 := by rw [eq_C_of_natDegree_eq_zero hfdeg, discr_C]
    have : IsEmpty (Fin f.natDegree) := by simp [hfdeg]
    simp [hdiscr, hfdeg, Finset.prod_of_isEmpty]
  · have hnonzero : algebraMap R L f.leadingCoeff ≠ 0 := by
      rw [← hr.leadingCoeff_map]
      exact leadingCoeff_ne_zero.mpr hzero
    have hpdeg : (∏ i, (X - C (r i))).natDegree = f.natDegree := by simp
    rw [← discr_map_of_natDegree_eq (algebraMap R L) hr.natDegree_map,
      hr.map_eq_C_mul_prod_X_sub_C,
      TauCeti.discr_C_mul _ hnonzero, hpdeg, discr_prod_X_sub_C]

end RootEnumeration

namespace Monic

variable {R : Type*} [CommRing R]

/-- **The root-product formula for a monic polynomial.** Number the roots of a monic `f` over an
extension `L`, with multiplicity, as `r : Fin f.natDegree → L`. Then the discriminant of `f` is
the square of the Vandermonde-like product of the differences of the roots. Numbering the whole
root multiset by `Fin f.natDegree` already says that `f` splits over `L`, so no splitting
hypothesis appears. -/
theorem discr_eq_prod_roots_sub_sq {L : Type*} [CommRing L] [IsDomain L]
    [Algebra R L] {f : R[X]} (hf : f.Monic) {r : Fin f.natDegree → L}
    (hr : (f.map (algebraMap R L)).roots = univ.val.map r) :
    algebraMap R L f.discr = ∏ i, ∏ j ∈ Ioi i, (r i - r j) ^ 2 := by
  simpa [hf.leadingCoeff] using
    discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq (isRootEnumeration_iff.mpr hr)

/-- The root-product formula for a monic polynomial that splits after base change, written against
a numbering `r : Fin n → L` of the root multiset with arbitrary cardinality `n`. -/
private theorem discr_eq_prod_roots_sub_sq_of_splits {L : Type*}
    [CommRing L] [IsDomain L] [Algebra R L] {f : R[X]} (hf : f.Monic)
    (hs : (f.map (algebraMap R L)).Splits) {n : ℕ} {r : Fin n → L}
    (hr : (f.map (algebraMap R L)).roots = univ.val.map r) :
    algebraMap R L f.discr = ∏ i, ∏ j ∈ Ioi i, (r i - r j) ^ 2 := by
  have hn : n = f.natDegree := by
    simpa [← hs.natDegree_eq_card_roots, hf.natDegree_map] using
      (congrArg Multiset.card hr).symm
  subst n
  exact hf.discr_eq_prod_roots_sub_sq hr

end Monic

end Polynomial

/-! ### The square root of the discriminant -/

namespace TauCeti

section DiscrSqrt

section Domain

variable {F : Type*} [CommRing F] {E : Type*} [CommRing E] [IsDomain E] [Algebra F E] {f : F[X]}

end Domain

section Numbering

variable {F E : Type*} [CommRing F] [CommRing E] [IsDomain E] [Algebra F E] {f : F[X]}

end Numbering

section NonmonicField

variable {F : Type*} [Field F] {f : F[X]}

end NonmonicField

end DiscrSqrt

end TauCeti

namespace Polynomial.Monic

section Domain

variable {F : Type*} [CommRing F] {E : Type*} [CommRing E] [IsDomain E] [Algebra F E] {f : F[X]}

end Domain

end Polynomial.Monic

/-! ### Separability -/

namespace Polynomial

variable {R : Type*} [CommRing R]

namespace Monic

/-- A monic polynomial is separable exactly when its discriminant is a unit. This is the
ring-level form of the criterion; over a field it reads `f.discr ≠ 0`. -/
@[simp]
theorem isUnit_discr_iff {f : R[X]} (hf : f.Monic) :
    IsUnit f.discr ↔ f.Separable := by
  -- Separability is coprimality of `f` with `f.derivative`, which
  -- `Polynomial.isUnit_resultant_iff_isCoprime` reads as a unit resultant; the discriminant
  -- differs from that resultant by the unit sign.
  rw [separable_def, ← isUnit_resultant_iff_isCoprime hf,
    ← hf.resultant_of_le (natDegree_derivative_le f),
    hf.resultant_deriv,
    IsUnit.mul_iff]
  simp [isUnit_one.neg.pow]

/-- Over a field, a monic polynomial is separable exactly when its discriminant is nonzero.

⚠ The field hypothesis is not decoration: `Polynomial.not_separable_X_pow_two_sub_one` records a
monic polynomial over `ℤ` with nonzero discriminant that is not separable. -/
@[simp]
theorem discr_ne_zero_iff {K : Type*} [Field K] {f : K[X]}
    (hf : f.Monic) : f.discr ≠ 0 ↔ f.Separable := by
  rw [← hf.isUnit_discr_iff, isUnit_iff_ne_zero]

end Monic

namespace Monic

end Monic

end Polynomial

/-! ### The discriminant of a power basis -/

namespace Algebra

/-- For a finite field extension with a power basis, the algebra discriminant of the power basis
is the polynomial discriminant of the minimal polynomial of its generator. Separability is not
needed: without it both sides vanish, the left because the trace form is identically zero and the
right because the minimal polynomial is inseparable. -/
theorem discr_powerBasis_eq_minpoly_discr {K L : Type*} [Field K] [Field L]
    [Algebra K L] (pb : PowerBasis K L) :
    Algebra.discr K pb.basis = (minpoly K pb.gen).discr := by
  let _ := pb.finite
  classical
  let E := AlgebraicClosure L
  let := fun a b : E ↦ Classical.propDecidable (Eq a b)
  have hs : ((minpoly K pb.gen).map (algebraMap K E)).Splits := IsAlgClosed.splits _
  -- A power basis is separable over `K` exactly when the whole extension is, since the number of
  -- embeddings of `L` into an algebraic closure is then the degree of the minimal polynomial.
  have hsep_of : IsSeparable K pb.gen → Algebra.IsSeparable K L := fun h ↦ by
    rw [← Field.finSepDegree_eq_finrank_iff,
      Field.finSepDegree_eq_of_isAlgClosed (F := K) (E := L) (K := E),
      AlgHom.natCard_of_powerBasis pb h hs, PowerBasis.finrank pb]
  by_cases hsepL : Algebra.IsSeparable K L
  case neg =>
    -- The inseparable case: the trace form vanishes identically, and so does the discriminant of
    -- the minimal polynomial, which is monic and not separable.
    have hzero : traceMatrix K pb.basis = 0 := by
      ext i j
      simp [traceMatrix_apply, traceForm_apply,
        trace_eq_zero_of_not_isSeparable hsepL]
    have hminpoly : ¬ (minpoly K pb.gen).Separable := fun h ↦ hsepL (hsep_of h)
    have : Nonempty (Fin pb.dim) := ⟨⟨0, pb.dim_pos⟩⟩
    rw [discr_def, hzero, Matrix.det_zero,
      eq_comm, ← not_ne_iff, (minpoly.monic pb.isIntegral_gen).discr_ne_zero_iff]
    exact hminpoly
  have e : Fin pb.dim ≃ (L →ₐ[K] E) := by
    refine Fintype.equivOfCardEq ?_
    rw [Fintype.card_fin, AlgHom.card]
    exact (PowerBasis.finrank pb).symm
  have hr := pb.roots_map_minpoly_eq_map_algHom e
  apply (algebraMap K E).injective
  rw [discr_powerBasis_eq_prod K E pb e,
    (minpoly.monic pb.isIntegral_gen).discr_eq_prod_roots_sub_sq_of_splits hs hr]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  ring

end Algebra

/-! ### The failure of the separability criterion over a ring -/

namespace Polynomial

end Polynomial

/-! ### Comparison with the discriminant of a quadratic -/

namespace Polynomial

variable {R : Type*} [CommRing R]

end Polynomial

/-! ### Comparison with the discriminant of a cubic -/

namespace Cubic

variable {R : Type*} [CommRing R]

end Cubic

/-! ### The discriminant of a monic quartic -/

namespace Polynomial

variable {R : Type*} [CommRing R]

namespace Monic

end Monic

end Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R]

end TauCeti

namespace Multiset

variable {K : Type*} [CommRing K]

end Multiset

namespace Finset

variable {K ι : Type*} [CommRing K] [DecidableEq ι]

end Finset
