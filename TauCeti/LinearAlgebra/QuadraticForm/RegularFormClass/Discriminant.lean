/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.FieldTheory.SquareClassGroup.Multiplicative
public import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Semiring
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic


/-!
Over a field in which two is invertible, a regular quadratic form is diagonalizable, and the
product of the weights of a diagonalization is well defined modulo squares. That square class is
the **discriminant** `d(q)`; correcting it by the sign `(-1)^{m(m-1)/2}` in rank `m` gives the
**signed discriminant** `d±(q)`, the variant that vanishes on a hyperbolic plane and is unchanged
by adding one.

Both invariants are defined on `TauCeti.RegularFormClass`, the carrier of isometry classes of
regular forms, so they are invariants of a form up to isometry by construction. Well-definedness
is a Gram-determinant computation: the Gram matrix of a diagonal presentation in the standard
basis is the diagonal matrix of its weights, and an isometry of the coordinate spaces changes that
matrix by a congruence, hence changes its determinant — the product of the weights — by the square
of a unit.

The sign is recorded as `m.choose 2` rather than as the truncated quotient `m * (m - 1) / 2`; the
two agree by `Nat.choose_two_right`, and only the parity matters, because the square-class group
is killed by two.

* `TauCeti.RegularFormClass.discr` and `TauCeti.RegularFormClass.discrHom`: the discriminant of an
  isometry class, and its packaging as an additive homomorphism for the orthogonal sum.
* `TauCeti.RegularFormClass.signedDiscr`: the signed discriminant.

* `TauCeti.squareClass_prod_eq_of_equivalent`: isometric diagonal presentations have weight
  products in the same square class.
* `TauCeti.equivalent_presentedForm_hyperbolicPlane_of_squareClass_prod_eq_neg_one`: a binary
  presentation whose weight product has square class `[-1]` presents a hyperbolic plane.
* `TauCeti.RegularFormClass.discr_add` and `TauCeti.RegularFormClass.discr_mul`: the discriminant
  of an orthogonal sum is the sum of the discriminants, and the discriminant of a tensor product
  of classes of ranks `m` and `n` is `d(q)^n d(r)^m`.
* `TauCeti.RegularFormClass.signedDiscr_add` and `TauCeti.RegularFormClass.signedDiscr_mul`: the
  signed discriminant of an orthogonal sum picks up the sign `(-1)^{mn}`, and that of a tensor
  product is `(-1)^{mn(mn-1)/2} d(q)^n d(r)^m`.
* `TauCeti.discr_formClass_eq_squareClass`: the discriminant of a regular form is the square
  class of its Gram determinant in any basis.
* `TauCeti.RegularFormClass.discr_mk_rankOne_mul` and
  `TauCeti.RegularFormClass.signedDiscr_mk_rankOne_mul`: scaling by `a` adds
  `m • squareClass a` to the (signed) discriminant of a class of rank `m`.
* `TauCeti.RegularFormClass.discr_mk_rankOne_mul_of_even` and
  `TauCeti.RegularFormClass.signedDiscr_mk_rankOne_mul_of_even`: scaling a class of even rank
  leaves its (signed) discriminant unchanged.
* `TauCeti.RegularFormClass.discr_mk_rankOne_add`: adjoining the line `⟨a⟩` adds
  `squareClass a` to the discriminant.
* `TauCeti.RegularFormClass.eq_one_of_rank_eq_one_of_discr_eq_zero`: a rank-one class of trivial
  discriminant is `⟨1⟩`.
* `TauCeti.RegularFormClass.mk_rankOne_mul_self`: scaling twice by the same unit is the identity,
  `⟨a⟩ ⊗ ⟨a⟩ ≅ ⟨1⟩`.
* `TauCeti.RegularFormClass.exists_eq_mk_neg_neg_mul`: a rank-three class with trivial
  discriminant has a presentation `⟨-a, -b, ab⟩`.
* `TauCeti.RegularFormClass.signedDiscr_mk_rankOne`: `d±⟨a⟩ = squareClass a`.
* `TauCeti.RegularFormClass.discr_natCast` and `TauCeti.RegularFormClass.signedDiscr_natCast`:
  the sum of `n` squares `n⟨1⟩` has trivial discriminant and signed discriminant
  `C(n,2) • squareClass (-1)`.
* `TauCeti.RegularFormClass.discr_hyperbolicClass` and
  `TauCeti.RegularFormClass.signedDiscr_hyperbolicClass`: the discriminant of a hyperbolic plane
  is the class of `-1`, and its signed discriminant is trivial.
* `TauCeti.RegularFormClass.signedDiscr_add_hyperbolicClass`: adding a hyperbolic plane leaves the
  signed discriminant unchanged.
* `TauCeti.RegularFormClass.eq_hyperbolicClass_of_rank_eq_two_of_discr_eq_neg_one`: a binary
  class of discriminant `[-1]` is the hyperbolic class.

* T. Y. Lam, *Introduction to Quadratic Forms over Fields* (2005), Chapter II, §2.
* O. T. O'Meara, *Introduction to Quadratic Forms* (1973), §58.
-/

public section

open QuadraticMap QuadraticForm

namespace TauCeti

universe u v

variable {K : Type u} [Field K] [Invertible (2 : K)]

/-! ### The discriminant of a diagonal presentation -/

/-- Isometric diagonal presentations have weight products in the same square class, which is what
makes the discriminant an invariant of an isometry class. -/
theorem squareClass_prod_eq_of_equivalent {p q : RegularFormPresentation K}
    (h : (presentedForm p).Equivalent (presentedForm q)) :
    squareClass (∏ i, p.2 i) = squareClass (∏ i, q.2 i) := by
  obtain ⟨n, w⟩ := p
  obtain ⟨m, v⟩ := q
  obtain rfl : n = m := fst_eq_of_presentedForm_equivalent h
  rw [presentedForm_eq_weightedSumSquares, presentedForm_eq_weightedSumSquares] at h
  exact (squareClass_eq_iff_isSquare_mul _ _).mpr (isSquare_prod_mul_prod_of_equivalent h)

/-- A binary regular-form presentation whose weight product has square class `[-1]` presents a
hyperbolic plane. -/
theorem equivalent_presentedForm_hyperbolicPlane_of_squareClass_prod_eq_neg_one
    (w : Fin 2 → Kˣ) (h : squareClass (w 0 * w 1) = squareClass (-1 : Kˣ)) :
    (presentedForm ⟨2, w⟩).Equivalent (hyperbolicPlane K) := by
  have hdisc : IsSquare (w 0 * w 1 * ((1 : Kˣ) * (-1))) := by
    rw [← squareClass_eq_iff_isSquare_mul]
    simpa only [one_mul] using h
  rw [presentedForm_two]
  exact equivalent_weightedSumSquares_hyperbolicPlane_of_isSquare hdisc

namespace RegularFormClass

/-! ### The discriminant -/

/-- **The discriminant of an isometry class of regular quadratic forms**: the product of the
weights of any diagonalization of the form, taken modulo squares. -/
def discr : RegularFormClass K → SquareClassGroup K :=
  Quotient.lift (fun p => squareClass (∏ i, p.2 i)) fun _ _ h =>
    squareClass_prod_eq_of_equivalent h

/-- The discriminant of the class of a presentation is the square class of its weight product. -/
@[simp]
theorem discr_mk (p : RegularFormPresentation K) :
    discr (Quotient.mk (regularFormSetoid K) p) = squareClass (∏ i, p.2 i) :=
  (rfl)

/-- **The discriminant of an orthogonal sum is the sum of the discriminants**:
`d(q ⊥ r) = d(q) + d(r)` in the additively written square-class group. -/
@[simp]
theorem discr_add (x y : RegularFormClass K) : discr (x + y) = discr x + discr y := by
  refine Quotient.inductionOn₂ x y fun p q => ?_
  rw [RegularFormClass.mk_add_mk, discr_mk, discr_mk, discr_mk, ← squareClass_mul,
    RegularFormPresentation.prod_append]

-- Not `@[simp]`: `RegularFormClass K` is a semiring in downstream modules, where
-- `nsmul_eq_mul` rewrites the left-hand side and makes this declaration fail `simpNF`.

/-! ### The signed discriminant -/

end RegularFormClass

/-! ### Regular forms and the standard examples -/

/-- The discriminant of a regular form is computed by any of its diagonalizations. -/
theorem discr_formClass {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (p : RegularFormPresentation K)
    (hp : Q.Equivalent (presentedForm p)) :
    RegularFormClass.discr (formClass Q hQ) = squareClass (∏ i, p.2 i) := by
  rw [formClass_mk Q hQ p hp, RegularFormClass.discr_mk]

/-- The discriminant of the hyperbolic class is the class of `-1`. -/
@[simp]
theorem RegularFormClass.discr_hyperbolicClass :
    RegularFormClass.discr (hyperbolicClass K) = squareClass (-1 : Kˣ) := by
  rw [← formClass_hyperbolicPlane,
    discr_formClass _ _ (⟨2, ![1, -1]⟩ : RegularFormPresentation K)
      (by rw [presentedForm_one_neg_one]; exact QuadraticMap.Equivalent.refl _)]
  simp [Fin.prod_univ_two]

/-- A class of rank two whose discriminant is the class of `-1` is the hyperbolic class: in rank
two the discriminant is a complete invariant of hyperbolicity. -/
theorem RegularFormClass.eq_hyperbolicClass_of_rank_eq_two_of_discr_eq_neg_one
    {x : RegularFormClass K}
    (hrank : RegularFormClass.rank x = 2)
    (hdiscr : RegularFormClass.discr x = squareClass (-1 : Kˣ)) : x = hyperbolicClass K := by
  induction x using Quotient.inductionOn with
  | h p =>
    obtain ⟨n, w⟩ := p
    rw [RegularFormClass.rank_mk] at hrank
    subst hrank
    rw [RegularFormClass.discr_mk, Fin.prod_univ_two] at hdiscr
    rw [hyperbolicClass_def, RegularFormClass.mk_eq_mk_iff]
    refine (equivalent_presentedForm_hyperbolicPlane_of_squareClass_prod_eq_neg_one w hdiscr).trans
      (equivalent_presentedForm_hyperbolicPlane_of_squareClass_prod_eq_neg_one
        ![1, -1] (by simp)).symm

end TauCeti

namespace RingHom

variable {K L : Type*} [Field K] [Field L] [Invertible (2 : L)]

end RingHom
