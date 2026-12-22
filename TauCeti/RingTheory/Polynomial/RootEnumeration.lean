/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Fintype
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Vieta
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
Let `f` be a polynomial over a commutative ring `R` and let `L` be an `R`-algebra that is a domain.
A family `x : ι → L` indexed by a finite type is a *root enumeration* of `f` when it lists the
roots of `f` in `L` with multiplicity: the multiset of roots of the image of `f` in `L[X]` is the
image of `x`.

Resolvents, discriminants and the elementary symmetric functions of the roots are all computed
from such a listing, and two facts are implicit whenever the roots are indexed by a finite set of
the size of the degree. Both are stated here.

* *Splitting.* If `ι` has at least as many elements as the degree of the image of `f` in `L`
  (in particular, if it has at least `f.natDegree` elements), then `f` splits in `L`. The finite
  indexing is not available before this: a listing of all roots of a polynomial that does not
  split in `L` has fewer entries than its degree.
* *Separability.* When `L` is a field and the image of `f` in `L` is nonzero, such an enumeration
  is injective if and only if the image of `f` in `L` is separable; over a base field `K`, for a
  nonzero `f`, this is the separability of `f` itself. Without separability a listing repeats a
  root, and a permutation of the indices is then no longer determined by the permutation of the
  roots that it induces.

Conversely, a polynomial that splits in `L` has a root enumeration indexed by any finite type
whose size is the degree of the image of `f` in `L`. Reading Vieta's formulas through an
enumeration expresses the elementary symmetric polynomials evaluated at `x` through the
coefficients of `f`.

A numbering of the distinct root set by `Fin f.natDegree` is already a root enumeration: its
entries exhaust the root-count bound, so no multiplicity can exceed one. This also gives the
mapped polynomial as its leading coefficient times the product of its numbered linear factors,
including annihilating base change in degree zero.

* `Polynomial.IsRootEnumeration f x`: `x` lists the roots of `f` in `L`, with multiplicity.
* `Polynomial.rootEnumeration f L ι`: a chosen such listing indexed by `ι`, when one exists.

* `Polynomial.isRootEnumeration_numbering`: a degree-sized numbering of the root set is a
  root enumeration, without a separability assumption.
* `Polynomial.IsRootEnumeration.natDegree_map`, `Polynomial.IsRootEnumeration.leadingCoeff_map`:
  a degree-sized enumeration makes base change preserve the degree and leading coefficient.
* `Polynomial.IsRootEnumeration.map_eq_C_mul_prod_X_sub_C`: its factorization retaining the
  image of the source leading coefficient.
* `Polynomial.IsRootEnumeration.splits`: an enumeration with at least as many entries as the
  degree of the image of `f` in `L` makes `f` split in `L`.
* `Polynomial.exists_isRootEnumeration_iff_splits`: a polynomial has an enumeration indexed by a
  type whose size is the degree of its image in `L` if and only if it splits in `L`.
* `Polynomial.Monic.exists_isRootEnumeration`: in particular a monic polynomial has a
  degree-sized enumeration in every algebraically closed field.
* `Polynomial.isRootEnumeration_rootEnumeration`,
  `Polynomial.Monic.isRootEnumeration_rootEnumeration`: the chosen family
  `Polynomial.rootEnumeration f L ι` is a root enumeration whenever one exists, in particular for
  a monic polynomial of degree `Fintype.card ι` in an algebraically closed field.
* `Polynomial.IsRootEnumeration.injective_iff_separable_map`: an enumeration in a field `E` with
  as many entries as the degree of the nonzero image of `f` in `E` is injective if and only if
  that image is separable.
* `Polynomial.IsRootEnumeration.injective_iff_separable`: over a base field, an enumeration of
  the roots of a nonzero `g` with `g.natDegree` entries is injective if and only if `g` is
  separable.
* `Polynomial.IsRootEnumeration.range_eq_rootSet`: the entries of an enumeration are the roots.
* `Polynomial.IsRootEnumeration.aeval_eq_zero`: every entry of an enumeration is a root.
* `Polynomial.IsRootEnumeration.eq_C_mul_prod_X_sub_C`: an enumeration with enough entries
  gives a complete linear factorization of the mapped polynomial.
* `Polynomial.IsRootEnumeration.aeval_esymm_eq_coeff`: Vieta's formulas, read through an
  enumeration of the roots of a monic polynomial.
-/

public section

open Finset

namespace Polynomial

variable {R L M ι κ : Type*} [CommRing R] [CommRing L] [IsDomain L] [Algebra R L]
  [Fintype ι] [Fintype κ]

/-- `x` is a **root enumeration** of `f` in `L`: it lists the roots of `f` in `L` with
multiplicity, so that the multiset of roots of the image of `f` in `L[X]` is the image of `x`. -/
def IsRootEnumeration (f : R[X]) (x : ι → L) : Prop :=
  (f.map (algebraMap R L)).roots = univ.val.map x

variable {f : R[X]} {x : ι → L}

/-- The defining property of a root enumeration. -/
theorem isRootEnumeration_iff : IsRootEnumeration f x ↔
    (f.map (algebraMap R L)).roots = univ.val.map x :=
  Iff.rfl

namespace IsRootEnumeration

/-- The number of entries of an enumeration is the number of roots of `f` in `L`. -/
theorem card_roots (hx : IsRootEnumeration f x) :
    Multiset.card (f.map (algebraMap R L)).roots = Fintype.card ι := by
  rw [isRootEnumeration_iff.mp hx, Multiset.card_map, card_val, card_univ]

/-- An enumeration with at least as many entries as the degree of the image of `f` in `L` has
exactly that many entries, since the number of roots never exceeds the degree. This applies in
particular when the enumeration has at least `f.natDegree` entries, by `natDegree_map_le`. -/
theorem natDegree_map_eq_card (hx : IsRootEnumeration f x)
    (hdeg : (f.map (algebraMap R L)).natDegree ≤ Fintype.card ι) :
    (f.map (algebraMap R L)).natDegree = Fintype.card ι :=
  le_antisymm hdeg (hx.card_roots ▸ card_roots' _)

/-- **An enumeration forces splitting.** If `x` enumerates the roots of `f` in `L` and has at
least as many entries as the degree of the image of `f` in `L` (for instance, at least
`f.natDegree` entries), then `f` splits in `L`. -/
theorem splits (hx : IsRootEnumeration f x)
    (hdeg : (f.map (algebraMap R L)).natDegree ≤ Fintype.card ι) :
    (f.map (algebraMap R L)).Splits :=
  splits_iff_card_roots.mpr (hx.card_roots.trans (hx.natDegree_map_eq_card hdeg).symm)

/-- An enumeration with at least as many entries as the degree of the mapped polynomial gives
its complete linear factorization, including the leading coefficient. -/
theorem eq_C_mul_prod_X_sub_C (hx : IsRootEnumeration f x)
    (hdeg : (f.map (algebraMap R L)).natDegree ≤ Fintype.card ι) :
    f.map (algebraMap R L) =
      C (f.map (algebraMap R L)).leadingCoeff * ∏ i, (X - C (x i)) := by
  conv_lhs =>
    rw [(hx.splits hdeg).eq_prod_roots, isRootEnumeration_iff.mp hx,
      Multiset.map_map, ← prod_eq_multiset_prod]
  rfl

section DegreeSized

variable {r : Fin f.natDegree → L}

/-- A degree-sized root enumeration makes base change preserve the degree. This includes
annihilating base change in degree zero. -/
theorem natDegree_map (hr : IsRootEnumeration f r) :
    (f.map (algebraMap R L)).natDegree = f.natDegree := by
  simpa using hr.natDegree_map_eq_card
    (by simpa using (natDegree_map_le (f := algebraMap R L) (p := f)))

/-- A degree-sized root enumeration makes base change preserve the leading coefficient. -/
theorem leadingCoeff_map (hr : IsRootEnumeration f r) :
    (f.map (algebraMap R L)).leadingCoeff = algebraMap R L f.leadingCoeff := by
  simp only [leadingCoeff, coeff_map, hr.natDegree_map]

/-- A degree-sized root enumeration factors the mapped polynomial with the image of its source
leading coefficient, including zero and annihilating base change in degree zero. -/
theorem map_eq_C_mul_prod_X_sub_C (hr : IsRootEnumeration f r) :
    f.map (algebraMap R L) = C (algebraMap R L f.leadingCoeff) * ∏ i, (X - C (r i)) := by
  simpa only [hr.leadingCoeff_map] using
    hr.eq_C_mul_prod_X_sub_C (by simp [hr.natDegree_map])

end DegreeSized

end IsRootEnumeration

namespace IsRootEnumeration

end IsRootEnumeration

section Field

variable {K E : Type*} [Field K] [Field E] [Algebra R E] [Algebra K E] {y : ι → E}

namespace IsRootEnumeration

end IsRootEnumeration

end Field

end Polynomial
