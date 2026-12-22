/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Topology.Separation.Basic
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
This file provides the purely combinatorial part of the theory: Weil divisors are finite formal
integer sums of points. The scheme-theoretic predicates which decide which points are
codimension-one points, the principal-divisor map, and the comparison with Cartier divisors are not
part of this file.

The API here records the free-abelian-group operations: point divisors, effectivity, pushforward of
formal sums along a map of point sets, and both the unweighted degree and the weighted degree used
for curves over a field. It also packages the degree-zero subgroups of `WeilDivisor X`, which are
the codomains of the degree-corrected representatives and of the restricted pushforwards. When the
points form a `T1` space, a divisor vanishes on a punctured neighbourhood of every point, since its
support is finite.

* `WeilDivisor X`: finite formal integer sums of points of `X`, with `coeff` and `ofPoint`.
* Effective divisors are those with `0 ≤ D` in the coefficientwise order (`nonneg_iff`); they
  form the submonoid `AddSubmonoid.nonneg (WeilDivisor X)`.
* `pushforward`, `pullback`: change of the point set along a map, respectively an injective map.
* `degree`, `weightedDegree`, `degreeZeroSubgroup`, `weightedDegreeZeroSubgroup`: the degrees and
  their kernels.
* `pointDifference`, `weightedPointBaseDifference`: the divisors `[x] - [y]` and
  `[x] - w x • [x₀]`. The first has degree zero; the second has weighted degree zero when
  `w x₀ = 1`.
* `weightedAbelJacobiDegreeZeroDivisor`: the degree-corrected representative of a divisor, as an
  additive map to `weightedDegreeZeroSubgroup w` (not to `WeilDivisor X`), for a base point with
  `w x₀ = 1`.
* `pushforwardDegreeZero`, `pushforwardWeightedDegreeZero`: pushforward restricted to the
  degree-zero subgroups.

For a curve over `k`, the intended weighted degree has weight
`x ↦ [κ(x) : k]`; this file only supplies the formal finite-sum operation against an arbitrary
integer-valued weight.
-/

public section

namespace TauCeti

namespace AlgebraicGeometry

/-- A Weil divisor on a type of points `X` is a finite formal integer sum of points of `X`. -/
abbrev WeilDivisor (X : Type*) : Type _ :=
  X →₀ ℤ

namespace WeilDivisor

variable {X Y Z : Type*}

noncomputable section

/-- The coefficient of a point in a Weil divisor. -/
@[expose] def coeff (D : WeilDivisor X) (x : X) : ℤ :=
  D x

@[simp]
lemma coeff_zero (x : X) : coeff (0 : WeilDivisor X) x = 0 :=
  rfl

@[simp]
lemma coeff_add (D E : WeilDivisor X) (x : X) :
    coeff (D + E) x = coeff D x + coeff E x :=
  rfl

@[simp]

lemma coeff_neg (D : WeilDivisor X) (x : X) : coeff (-D) x = -coeff D x :=
  rfl


@[simp]
lemma coeff_sub (D E : WeilDivisor X) (x : X) :
    coeff (D - E) x = coeff D x - coeff E x :=
  rfl

/-- The coefficient of an integer multiple of a Weil divisor is the corresponding multiple of
the coefficient. -/
@[simp]
lemma coeff_zsmul (n : ℤ) (D : WeilDivisor X) (x : X) :
    coeff (n • D) x = n * coeff D x :=
  rfl

@[ext]
lemma ext {D E : WeilDivisor X} (h : ∀ x, coeff D x = coeff E x) : D = E :=
  Finsupp.ext h

/-- A point lies in the support of a Weil divisor exactly when its coefficient is nonzero. This
is the `coeff`-level restatement of `Finsupp.mem_support_iff`. -/
@[grind =]
lemma mem_support_iff {D : WeilDivisor X} {x : X} : x ∈ D.support ↔ coeff D x ≠ 0 :=
  Finsupp.mem_support_iff

/-- The prime/point divisor supported at a single point with coefficient `1`. -/
noncomputable def ofPoint (x : X) : WeilDivisor X :=
  Finsupp.single x 1

@[simp]
lemma coeff_ofPoint_self (x : X) : coeff (ofPoint x) x = 1 :=
  Finsupp.single_eq_same

@[simp]
lemma coeff_ofPoint_of_ne {x y : X} (h : y ≠ x) : coeff (ofPoint x) y = 0 :=
  Finsupp.single_eq_of_ne h

/-- The scaled point divisor `b • ofPoint a` is the single spike `Finsupp.single a b`. This is the
`ofPoint`/`Finsupp.single` bridge in its integer-scaled form, shared by the divisor files that
expand a divisor into its point contributions. -/
lemma single_eq_zsmul_ofPoint (a : X) (b : ℤ) :
    (Finsupp.single a b : WeilDivisor X) = b • ofPoint a :=
  (Finsupp.smul_single_one a b).symm

/-- A divisor is effective when it is nonnegative in the coefficientwise order, `0 ≤ D`, that is,
when every coefficient is nonnegative. Effective divisors form the submonoid
`AddSubmonoid.nonneg (WeilDivisor X)`. -/
lemma nonneg_iff (D : WeilDivisor X) : 0 ≤ D ↔ ∀ x, 0 ≤ coeff D x :=
  Iff.rfl

/-- An effective divisor has nonnegative coefficients. -/
lemma coeff_nonneg {D : WeilDivisor X} (hD : 0 ≤ D) (x : X) : 0 ≤ coeff D x :=
  hD x

/-- A nonzero effective divisor has some point with positive coefficient. -/
lemma exists_pos_coeff_of_ne_zero {D : WeilDivisor X} (hD : 0 ≤ D) (hD0 : D ≠ 0) :
    ∃ x, 0 < coeff D x := by
  by_contra! h
  exact hD0 (le_antisymm h hD)

/-- The divisor of a single point is effective. -/
@[simp]
lemma ofPoint_nonneg (x : X) : 0 ≤ ofPoint x :=
  Finsupp.single_nonneg.2 zero_le_one

/-- Push forward a formal divisor along a map of point sets by summing coefficients over
fibres. -/
noncomputable def pushforward (f : X → Y) : WeilDivisor X →+ WeilDivisor Y :=
  Finsupp.mapDomain.addMonoidHom f

/-- The explicit unfolding equation for formal pushforward: `pushforward f D` is `D.mapDomain f`.
Use this for manual rewriting rather than as a simp normal form. -/
lemma pushforward_apply (f : X → Y) (D : WeilDivisor X) :
    pushforward f D = D.mapDomain f :=
  (rfl)

/-- The coefficient of the pushed-forward divisor at `y` is the sum of the coefficients over
the fibre of `f` above `y`. -/
lemma coeff_pushforward [DecidableEq Y] (f : X → Y) (D : WeilDivisor X) (y : Y) :
    coeff (pushforward f D) y = ∑ x ∈ D.support with f x = y, coeff D x := by
  simp [coeff, pushforward_apply, Finsupp.mapDomain, Finsupp.sum, Finsupp.single_apply,
    Finset.sum_filter]

lemma pushforward_zero (f : X → Y) : pushforward f (0 : WeilDivisor X) = 0 :=
  map_zero (pushforward f)

@[simp]
lemma pushforward_add (f : X → Y) (D E : WeilDivisor X) :
    pushforward f (D + E) = pushforward f D + pushforward f E :=
  map_add (pushforward f) D E

@[simp]
lemma pushforward_ofPoint (f : X → Y) (x : X) :
    pushforward f (ofPoint x) = ofPoint (f x) := by
  simp [pushforward_apply, ofPoint, Finsupp.mapDomain_single]

-- Runs before `Finsupp.domCongr_apply` expands the reindexing.

/-- Pull a formal divisor back along an injective map of point sets by reading its coefficients
only at the points in the image.  For the inclusion of an open chart into a curve this is the
restriction of a divisor to the chart: the coefficients outside the image are discarded. -/
@[expose] noncomputable def pullback {f : X → Y} (hf : Function.Injective f) :
    WeilDivisor Y →+ WeilDivisor X :=
  Finsupp.comapDomain.addMonoidHom hf

@[simp]
lemma coeff_pullback {f : X → Y} (hf : Function.Injective f) (D : WeilDivisor Y) (x : X) :
    coeff (pullback hf D) x = coeff D (f x) :=
  Finsupp.comapDomain_apply f D hf.injOn x

@[simp]
lemma pullback_pushforward {f : X → Y} (hf : Function.Injective f) (D : WeilDivisor X) :
    pullback hf (pushforward f D) = D := by
  simp [pullback, pushforward_apply, Finsupp.comapDomain_mapDomain f hf]

@[simp]
lemma pullback_ofPoint {f : X → Y} (hf : Function.Injective f) (x : X) :
    pullback hf (ofPoint (f x)) = ofPoint x := by
  rw [← pushforward_ofPoint f x, pullback_pushforward]

/-- A point divisor outside the image of `f` restricts to zero. -/
lemma pullback_ofPoint_of_notMem_range {f : X → Y} (hf : Function.Injective f) {y : Y}
    (hy : y ∉ Set.range f) : pullback hf (ofPoint y) = 0 :=
  ext fun x => by
    rw [coeff_pullback, coeff_ofPoint_of_ne fun h : f x = y => hy ⟨x, h⟩, coeff_zero]

/-- A divisor supported in a set of points lies in the subgroup generated by the point divisors
of that set.  This is the freeness of the divisor group in the form used to describe a subgroup
by the points its members are allowed to involve. -/
lemma mem_closure_ofPoint_image_of_support_subset {S : Set X} {D : WeilDivisor X}
    (hD : ↑D.support ⊆ S) : D ∈ AddSubgroup.closure (ofPoint '' S) := by
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  have : D ∈ Finsupp.supported ℤ ℤ S := hD
  rwa [Finsupp.supported_eq_span_single] at this

/-- The unweighted degree of a Weil divisor, summing its coefficients.  On a curve over a
non-algebraically-closed field, use `weightedDegree` with residue-field degrees instead. -/
@[expose] noncomputable def degree : WeilDivisor X →+ ℤ :=
  Finsupp.degree

@[simp]
lemma degree_pushforward (f : X → Y) (D : WeilDivisor X) :
    degree (pushforward f D) = degree D := by
  simp [degree, pushforward_apply, Finsupp.degree_mapDomain]

/-- The weighted degree of a Weil divisor against an integer-valued weight on points.

For a curve over `k`, the intended weight is `x ↦ [κ(x) : k]`. -/
noncomputable def weightedDegree (w : X → ℤ) : WeilDivisor X →+ ℤ :=
  Finsupp.weight w

/-- The weighted degree is Mathlib's `Finsupp.weight`: rewrite with this lemma to use the
`Finsupp.weight` API. -/
lemma weightedDegree_eq_weight (w : X → ℤ) : weightedDegree w = Finsupp.weight w :=
  (rfl)

lemma weightedDegree_apply (w : X → ℤ) (D : WeilDivisor X) :
    weightedDegree w D = D.sum fun x n => n * w x := by
  simp only [weightedDegree_eq_weight, Finsupp.weight_apply, smul_eq_mul]

@[simp]
lemma weightedDegree_zero (w : X → ℤ) : weightedDegree w (0 : WeilDivisor X) = 0 :=
  map_zero (weightedDegree w)

@[simp]
lemma weightedDegree_ofPoint (w : X → ℤ) (x : X) :
    weightedDegree w (ofPoint x) = w x := by
  simp [weightedDegree, ofPoint, Finsupp.weight_single]

@[simp]
lemma weightedDegree_pushforward (wY : Y → ℤ) (f : X → Y) (D : WeilDivisor X) :
    weightedDegree wY (pushforward f D) = weightedDegree (wY ∘ f) D := by
  simp [weightedDegree, Finsupp.weight, pushforward_apply]

/-- An effective divisor has nonnegative weighted degree when the weights are nonnegative on its
support. -/
lemma weightedDegree_nonneg {w : X → ℤ} {D : WeilDivisor X} (hw : ∀ x ∈ D.support, 0 ≤ w x)
    (hD : 0 ≤ D) : 0 ≤ weightedDegree w D := by
  rw [weightedDegree_apply]
  exact Finsupp.sum_nonneg fun x hx => mul_nonneg (coeff_nonneg hD x) (hw x hx)

/-- With strictly positive weights on the support, an effective divisor has weighted degree
zero iff it is zero. -/
lemma weightedDegree_eq_zero_iff_of_pos_on_support {w : X → ℤ}
    {D : WeilDivisor X} (hD : 0 ≤ D) (hw : ∀ x ∈ D.support, 0 < w x) :
    weightedDegree w D = 0 ↔ D = 0 := by
  refine ⟨fun hdeg ↦ by_contra fun hD0 ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨x, hxpos⟩ := exists_pos_coeff_of_ne_zero hD hD0
  have hxs : x ∈ D.support := mem_support_iff.mpr hxpos.ne'
  rw [weightedDegree_apply] at hdeg
  exact (Finsupp.sum_pos' (g := fun y n ↦ n * w y)
    (fun y hy ↦ mul_nonneg (coeff_nonneg hD y) (hw y hy).le)
    ⟨x, hxs, mul_pos hxpos (hw x hxs)⟩).ne' hdeg

/-- With strictly positive weights on the support, a nonzero effective divisor has positive
weighted degree. -/
lemma weightedDegree_pos_of_pos {w : X → ℤ} {D : WeilDivisor X} (hw : ∀ x ∈ D.support, 0 < w x)
    (hD : 0 ≤ D) (hD0 : D ≠ 0) : 0 < weightedDegree w D :=
  lt_of_le_of_ne (weightedDegree_nonneg (fun x hx => (hw x hx).le) hD) fun h =>
    hD0 ((weightedDegree_eq_zero_iff_of_pos_on_support hD hw).1 h.symm)

/-- The subgroup of divisors of unweighted degree zero.

For a smooth proper curve over an algebraically closed field this is the formal divisor group
whose quotient by principal divisors gives the abstract degree-zero Picard group. Over a
general field, use `weightedDegreeZeroSubgroup` with residue-field degrees as weights. -/
@[expose] noncomputable def degreeZeroSubgroup (X : Type*) : AddSubgroup (WeilDivisor X) :=
  (degree : WeilDivisor X →+ ℤ).ker

@[simp]
lemma mem_degreeZeroSubgroup (D : WeilDivisor X) :
    D ∈ degreeZeroSubgroup X ↔ degree D = 0 :=
  AddMonoidHom.mem_ker

@[simp]
lemma degree_coe_degreeZeroSubgroup (D : degreeZeroSubgroup X) :
    degree (D : WeilDivisor X) = 0 :=
  D.property

/-- Pushforward as a homomorphism on unweighted degree-zero divisors. -/
@[expose] noncomputable def pushforwardDegreeZero (f : X → Y) :
    degreeZeroSubgroup X →+ degreeZeroSubgroup Y where
  toFun D :=
    ⟨pushforward f D, by
      rw [mem_degreeZeroSubgroup, degree_pushforward, degree_coe_degreeZeroSubgroup]⟩
  map_zero' := Subtype.ext (pushforward_zero f)
  map_add' D E := Subtype.ext (pushforward_add f D E)

@[simp]
lemma pushforwardDegreeZero_apply (f : X → Y) (D : degreeZeroSubgroup X) :
    (pushforwardDegreeZero f D : WeilDivisor Y) = pushforward f D :=
  rfl

/-- The subgroup of divisors of weighted degree zero for a weight function on points.

For a curve over a field `k`, the intended weight is `x ↦ [κ(x) : k]`, giving the formal
degree-zero divisor group before principal divisors are introduced. -/
@[expose] noncomputable def weightedDegreeZeroSubgroup (w : X → ℤ) : AddSubgroup (WeilDivisor X) :=
  (weightedDegree w).ker

@[simp]
lemma mem_weightedDegreeZeroSubgroup (w : X → ℤ) (D : WeilDivisor X) :
    D ∈ weightedDegreeZeroSubgroup w ↔ weightedDegree w D = 0 :=
  AddMonoidHom.mem_ker

@[simp]
lemma weightedDegree_coe_weightedDegreeZeroSubgroup (w : X → ℤ)
    (D : weightedDegreeZeroSubgroup w) : weightedDegree w (D : WeilDivisor X) = 0 :=
  D.property


/-- The degree-corrected representative of a divisor in the weighted degree-zero divisor group.

For a weight-one base point `x₀`, this is `D - weightedDegree(D) • [x₀]`, viewed as a
weighted-degree-zero divisor. -/
noncomputable def weightedAbelJacobiDegreeZeroDivisor (w : X → ℤ) {x₀ : X} (hx₀ : w x₀ = 1) :
    WeilDivisor X →+ weightedDegreeZeroSubgroup w where
  toFun D := ⟨D - weightedDegree w D • ofPoint x₀, by
    rw [mem_weightedDegreeZeroSubgroup, map_sub, map_zsmul, weightedDegree_ofPoint, hx₀]
    simp⟩
  map_zero' := Subtype.ext <| by simp
  map_add' D E := Subtype.ext <| by
    simp only [AddSubgroup.coe_add, map_add, add_zsmul]
    exact add_sub_add_comm _ _ _ _

@[simp]
lemma coe_weightedAbelJacobiDegreeZeroDivisor (w : X → ℤ) {x₀ : X}
    (hx₀ : w x₀ = 1) (D : WeilDivisor X) :
    (weightedAbelJacobiDegreeZeroDivisor w hx₀ D : WeilDivisor X) =
      D - weightedDegree w D • ofPoint x₀ := by
  rfl

/-! ### Degree-corrected point divisors -/

/-- Pushforward as a homomorphism on weighted degree-zero divisors, when the target weight
pulls back to the source weight. -/
@[expose] noncomputable def pushforwardWeightedDegreeZero (wX : X → ℤ) (wY : Y → ℤ) (f : X → Y)
    (hw : ∀ x, wY (f x) = wX x) :
    weightedDegreeZeroSubgroup wX →+ weightedDegreeZeroSubgroup wY where
  toFun D :=
    ⟨pushforward f D, by
      rw [mem_weightedDegreeZeroSubgroup, weightedDegree_pushforward]
      simp [Function.comp_def, hw]⟩
  map_zero' := Subtype.ext (pushforward_zero f)
  map_add' D E := Subtype.ext (pushforward_add f D E)

@[simp]
lemma pushforwardWeightedDegreeZero_apply (wX : X → ℤ) (wY : Y → ℤ) (f : X → Y)
    (hw : ∀ x, wY (f x) = wX x) (D : weightedDegreeZeroSubgroup wX) :
    (pushforwardWeightedDegreeZero wX wY f hw D : WeilDivisor Y) = pushforward f D :=
  rfl

end

end WeilDivisor

end AlgebraicGeometry

end TauCeti
