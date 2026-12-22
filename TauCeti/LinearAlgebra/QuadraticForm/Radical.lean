/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
This file records basic properties of the radical of a quadratic form (such as its invariance under
negation and orthogonal products), the splitting of a form into its radical and quotient parts, and
general consequences of nondegeneracy, together with the two facts about the
quadratic form `x ↦ B x x` of a *symmetric* bilinear form `B` that a Clifford construction consumes:
its polar form is `2 • B`, and nondegeneracy passes from `B` to it as soon as `2` is invertible.

It also splits off the radical. The *regular part* of a quadratic map `Q` is the map
`Q.lift Q.radical le_rfl` that `Q` induces on the quotient by its radical. Over a field, `Q` is
isometric to the orthogonal sum of the zero form on its radical and its regular part, and any
splitting of `Q` as a zero form plus a map with trivial radical recovers both summands up to
isometry. This is the step that reduces the Witt decomposition of a possibly degenerate form to the
regular case.

* `QuadraticMap.radical_neg`: negating a quadratic map does not change its radical.
* `QuadraticMap.nondegenerate_neg`: negating a quadratic map does not change its nondegeneracy.
* `QuadraticMap.radical_smul`, `QuadraticMap.nondegenerate_smul_iff`: scaling a quadratic map by a
  unit does not change its radical or its nondegeneracy.
* `QuadraticMap.radical_prod_radical_le_radical_prod`: the product of two radicals lies in the
  radical of the orthogonal product, in every characteristic.
* `QuadraticMap.radical_prod`: the radical of an orthogonal product is the product of the radicals.
* `QuadraticMap.nondegenerate_prod_iff`: an orthogonal product is nondegenerate exactly when both
  factors are.
* `QuadraticMap.orthogonal_polarBilin_eq_radical_of_isCompl`: the polar orthogonal complement of
  a radical complement is the radical.
* `QuadraticMap.nondegenerate_restrict_of_isCompl_radical`: a radical complement is regular.
* `QuadraticForm.exists_equivalent_zero_radical_prod`: a quadratic form splits
  as the zero form on its radical and a regular complement.
* `QuadraticMap.finrank_radical_eq_of_equivalent_zero_prod` and
  `QuadraticMap.finrank_zeroPart_eq_of_equivalent_zero_prod`: the zero summand in a decomposition
  into a zero map and a map with trivial radical has finrank equal to the radical.
* `QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot`: a quadratic map whose polar form has
  trivial kernel is nondegenerate.
* `QuadraticMap.nondegenerate_of_isCompl`: a quadratic map vanishing on a submodule complementary
  to another, which its polar form pairs perfectly, is nondegenerate.
* `QuadraticMap.polarBilin_restrict`: polarization commutes with restriction to a submodule.
* `QuadraticMap.Nondegenerate.isCompl_orthogonal`: a finite-dimensional subspace on which the
  form restricts nondegenerately is complementary to its polar orthogonal complement.
* `QuadraticMap.Nondegenerate.nondegenerate_restrict_orthogonal`: in a regular quadratic space,
  the orthogonal complement of a finite-dimensional regular subspace is regular.
* `QuadraticMap.Nondegenerate.prod`: nondegeneracy passes to an orthogonal product.
* `QuadraticMap.Nondegenerate.ne_zero`: a nondegenerate quadratic map on a nontrivial module is
  nonzero.
* `QuadraticMap.Nondegenerate.polarBilin_ne_zero`: a nonzero vector has nonzero polar functional
  for a nondegenerate quadratic map when `2` is invertible.
* `QuadraticMap.Isometry.injective_of_radical_eq_bot`: an isometry out of a quadratic map with
  trivial radical is injective.
* `QuadraticMap.liftOfSurjective`: descent of a quadratic map along a surjective linear map whose
  kernel lies in the radical.
* `QuadraticMap.IsometryEquiv.restrictComplementLiftRadical`: the restriction to a complement of
  the radical is isometric to the descended form on the quotient.
* `QuadraticMap.IsometryEquiv.prodRadicalLiftOfIsCompl` and
  `QuadraticMap.IsometryEquiv.prodRadicalLift`: a quadratic map is isometric to the product of the
  zero form on its radical and the descended form on the quotient, given a complement or over a
  field, respectively.
* `QuadraticMap.exists_isUnit_of_ne_zero`: a nonzero quadratic form over a semifield has a vector of
  unit norm.
* `QuadraticMap.isUnit_apply_smul`: scaling a vector of unit norm by a unit preserves unit norm.
* `QuadraticMap.Nondegenerate.exists_isUnit`: the same conclusion for a nondegenerate form on a
  nontrivial vector space.
* `TauCeti.nondegenerate_of_span_singleton_eq_top`: a form on a line is nondegenerate when it is
  nonzero on a spanning vector.
* `QuadraticMap.Anisotropic.radical_eq_bot`: an anisotropic quadratic map has trivial radical.
* `QuadraticMap.Anisotropic.nondegenerate`: an anisotropic quadratic map is nondegenerate when
  `2` is invertible.
* `QuadraticForm.anisotropic_of_finrank_le_one`: a nondegenerate quadratic form on a space of
  dimension at most one is anisotropic.
* `LinearMap.BilinMap.polarBilin_toQuadraticMap_of_flip`: the polar form of the quadratic form of a
  symmetric bilinear form `B` is `2 • B`.
* `LinearMap.BilinForm.radical_toQuadraticMap`: the radical of the quadratic form of a symmetric
  bilinear form `B` equals the kernel of `B`.
* `LinearMap.BilinForm.nondegenerate_toQuadraticMap_iff`,
  `LinearMap.BilinForm.Nondegenerate.toQuadraticMap`: over a ring in which `2` is invertible, a
  symmetric bilinear form is nondegenerate exactly when its quadratic form is.
* `QuadraticMap.radical_zero_prod`: the radical of the orthogonal sum of a zero form with `Q`.
* `QuadraticMap.radical_lift_radical`, `QuadraticMap.nondegenerate_lift_radical`: the regular
  part has trivial radical, so it is nondegenerate when `2` is invertible.
* `QuadraticMap.radical_lift`: on the quotient by a submodule of the radical, the radical is the
  image of the radical.
* `QuadraticMap.Equivalent.lift_radical`: isometric maps have isometric regular parts.
* `QuadraticMap.equivalent_lift_radical_of_equivalent_zero_prod`,
  `QuadraticMap.nonempty_linearEquiv_radical_of_equivalent_zero_prod`: in any splitting
  `Q ≅ 0 ⊥ Q'` with `Q'` of trivial radical, `Q'` is the regular part and the zero summand lives
  on a copy of the radical.
* `QuadraticMap.ker_polarBilin_le_radical_iff`, `QuadraticMap.radical_eq_ker_polarBilin_iff`,
  `QuadraticMap.ker_polarBilin_lift`, `QuadraticMap.nondegenerate_polarBilin_lift_ker_polarBilin`,
  `QuadraticMap.nondegenerate_of_nondegenerate_polarBilin`: characteristic-free descent of `Q` to
  `M ⧸ Q.polarBilin.ker` with nondegenerate polar map when `Q` vanishes on `Q.polarBilin.ker`.
-/

public section

namespace QuadraticMap

variable {R M P : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup P]
  [Module R M] [Module R P]

/-- Polarization commutes with restricting a quadratic map to a submodule. -/
@[simp]
theorem polarBilin_restrict (Q : QuadraticMap R M P) (W : Submodule R M) :
    (Q.restrict W).polarBilin = Q.polarBilin.domRestrict₁₂ W W := by
  ext x y
  simp only [polarBilin_apply_apply, polar, restrict_apply,
    LinearMap.domRestrict₁₂_apply]
  rw [Submodule.coe_add]

variable {M' : Type*} [AddCommGroup M'] [Module R M']

/-- The radical of an orthogonal product is the product of the two radicals when two is
invertible. -/
@[simp]
theorem radical_prod [Invertible (2 : R)] (Q : QuadraticMap R M P) (Q' : QuadraticMap R M' P) :
    (Q.prod Q').radical = Q.radical.prod Q'.radical := by
  rw [radical_eq_ker_polarBilin, radical_eq_ker_polarBilin, radical_eq_ker_polarBilin]
  ext p
  simp only [Submodule.mem_prod, LinearMap.mem_ker, LinearMap.ext_iff,
    LinearMap.zero_apply]
  constructor
  · intro hp
    exact ⟨fun x ↦ by simpa using hp (x, 0), fun x ↦ by simpa using hp (0, x)⟩
  · rintro ⟨hp, hp'⟩ x
    simpa using congrArg₂ (· + ·) (hp x.1) (hp' x.2)

/-- An orthogonal product is nondegenerate exactly when both factors are, when two is
invertible. -/
@[simp]
theorem nondegenerate_prod_iff [Invertible (2 : R)] {Q : QuadraticMap R M P}
    {Q' : QuadraticMap R M' P} :
    (Q.prod Q').Nondegenerate ↔ Q.Nondegenerate ∧ Q'.Nondegenerate := by
  simp only [nondegenerate_iff_radical_eq_bot, radical_prod, Submodule.prod_eq_bot_iff]

/-- Restricting a quadratic form to a complement of its radical gives a nondegenerate form. -/
theorem nondegenerate_restrict_of_isCompl_radical [Invertible (2 : R)]
    (Q : QuadraticForm R M) {C : Submodule R M} (hC : IsCompl Q.radical C) :
    (Q.restrict C).Nondegenerate := by
  rw [← nondegenerate_polar_iff, polarBilin_restrict]
  apply LinearMap.IsSymm.nondegenerate_restrict_of_isCompl_ker
    (LinearMap.BilinForm.isSymm_iff.mp Q.isSymm_polarBilin)
  simpa only [← radical_eq_ker_polarBilin] using hC.symm

section QuotientRadicalIsometry

variable {N : Type*} [AddCommGroup N] [Module R N] {Q : QuadraticMap R M P}
  {S : QuadraticMap R N P}

/-- An isometry of quadratic maps descends to an isometry of their quotients by the radical. -/
noncomputable def IsometryEquiv.quotientRadical (e : Q.IsometryEquiv S) :
    (Q.lift Q.radical le_rfl).IsometryEquiv (S.lift S.radical le_rfl) where
  __ := Submodule.Quotient.equiv Q.radical S.radical e.toLinearEquiv e.map_radical
  map_app' x := by
    induction x using Submodule.Quotient.induction_on with
    | _ x => simp [Submodule.Quotient.equiv_apply, QuadraticMap.lift_mk]

end QuotientRadicalIsometry

section LiftOfSurjective

variable {N : Type*} [AddCommGroup N] [Module R N]

/-- Descend a quadratic map along a surjective linear map whose kernel lies in its radical.

Mathlib's `QuadraticMap.lift` descends along the quotient by a submodule of the radical.  A
quotient is usually presented instead by a surjection onto a concrete group — reduction modulo `m`
onto `ZMod m`, say — and this is that formulation. -/
noncomputable def liftOfSurjective (Q : QuadraticMap R M P) (f : M →ₗ[R] N)
    (hf : Function.Surjective f) (h : LinearMap.ker f ≤ Q.radical) : QuadraticMap R N P :=
  (Q.lift (LinearMap.ker f) h).comp (f.quotKerEquivOfSurjective hf).symm.toLinearMap

/-- The descended quadratic map takes the original value on every representative. -/
@[simp]
theorem liftOfSurjective_apply (Q : QuadraticMap R M P) (f : M →ₗ[R] N)
    (hf : Function.Surjective f) (h : LinearMap.ker f ≤ Q.radical) (x : M) :
    liftOfSurjective Q f hf h (f x) = Q x := by
  rw [liftOfSurjective, QuadraticMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, QuadraticMap.lift_mk]

end LiftOfSurjective

section QuotientByRadical

variable {N : Type*} [AddCommGroup N] [Module R N]


/-- The restriction of a quadratic map to a complement of its radical is isometric to the
quadratic map descended to the quotient by the radical. -/
noncomputable def IsometryEquiv.restrictComplementLiftRadical (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) :
    (Q.restrict W).IsometryEquiv (Q.lift Q.radical le_rfl) where
  toLinearEquiv := (Q.radical.quotientEquivOfIsCompl W hW).symm
  map_app' x := by
    -- Expose the quotient equivalence hidden by the isometry-equivalence coercion.
    change Q.lift Q.radical le_rfl ((Q.radical.quotientEquivOfIsCompl W hW).symm x) = _
    have hx : (Q.radical.quotientEquivOfIsCompl W hW).symm x =
        (Submodule.Quotient.mk (x : M) : M ⧸ Q.radical) :=
      LinearMap.congr_fun (Submodule.toLinearMap_symm_quotientEquivOfIsCompl hW) x
    rw [hx, QuadraticMap.lift_mk, QuadraticMap.restrict_apply]

/-- The inverse complement-to-quotient isometry is the quotient equivalence. -/
@[simp]
theorem IsometryEquiv.restrictComplementLiftRadical_symm_apply (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) (x : M ⧸ Q.radical) :
    (IsometryEquiv.restrictComplementLiftRadical Q W hW).symm x =
      Q.radical.quotientEquivOfIsCompl W hW x := by
  rfl

/-- The direct sum of a complement and the radical maps to their sum in the ambient module. -/
noncomputable def IsometryEquiv.restrictProdRadicalOfIsCompl (Q : QuadraticMap R M P)
    (W : Submodule R M) (hW : IsCompl Q.radical W) :
    ((Q.restrict W).prod (0 : QuadraticMap R Q.radical P)).IsometryEquiv Q where
  toLinearEquiv := W.prodEquivOfIsCompl Q.radical hW.symm
  map_app' x := by
    -- Expose the sum map underlying the direct-sum equivalence.
    change Q (W.prodEquivOfIsCompl Q.radical hW.symm x) = _
    rw [Submodule.coe_prodEquivOfIsCompl', QuadraticMap.prod_apply,
      QuadraticMap.restrict_apply, add_comm,
      (QuadraticMap.mem_radical_iff'.mp x.2.property).2]
    simp

end QuotientByRadical

section QuotientByRadical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

end QuotientByRadical

end QuadraticMap

namespace QuadraticMap.Nondegenerate

variable {R M M' P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup P] [Module R P]

/-- The orthogonal product of two nondegenerate quadratic maps is nondegenerate, when `2` is
invertible in the coefficient ring. -/
theorem prod [Invertible (2 : R)] {Q : QuadraticMap R M P} {Q' : QuadraticMap R M' P}
    (hQ : Q.Nondegenerate) (hQ' : Q'.Nondegenerate) : (Q.prod Q').Nondegenerate :=
  QuadraticMap.nondegenerate_prod_iff.2 ⟨hQ, hQ'⟩

/-- A nondegenerate quadratic map on a nontrivial module is nonzero. -/
theorem ne_zero [Nontrivial M] {Q : QuadraticMap R M P} (hQ : Q.Nondegenerate) : Q ≠ 0 := by
  intro hzero
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  apply hv
  have hm : v ∈ Q.radical := by
    rw [hzero, QuadraticMap.mem_radical_iff']
    simp
  rwa [hQ.radical_eq_bot, Submodule.mem_bot] at hm

section Orthogonal

variable {K : Type*} [Field K] [Invertible (2 : K)] {V : Type*} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} {W : Submodule K V} [FiniteDimensional K W]

/-- A finite-dimensional subspace on which a quadratic form restricts nondegenerately is
complementary to its orthogonal complement, even in an infinite-dimensional ambient space. -/
theorem isCompl_orthogonal (hW : (Q.restrict W).Nondegenerate) :
    IsCompl W (LinearMap.BilinForm.orthogonal Q.polarBilin W) := by
  have hpolar := QuadraticMap.nondegenerate_polar_iff.mpr hW
  rw [QuadraticMap.polarBilin_restrict] at hpolar
  apply LinearMap.BilinForm.isCompl_orthogonal_of_restrict_bijective Q.polarBilin W
    (Q.isSymm_polarBilin.restrict W)
  have hinj := LinearMap.ker_eq_bot.mp (LinearMap.BilinForm.Nondegenerate.ker_eq_bot hpolar)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hinj⟩

/-- In a regular quadratic space, the orthogonal complement of a finite-dimensional regular
subspace is regular, even when the ambient space is infinite-dimensional. -/
theorem nondegenerate_restrict_orthogonal (hQ : Q.Nondegenerate)
    (hW : (Q.restrict W).Nondegenerate) :
    (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin W)).Nondegenerate := by
  have hB : Q.polarBilin.Nondegenerate := QuadraticMap.nondegenerate_polar_iff.mpr hQ
  have hBsymm : Q.polarBilin.IsRefl := Q.isSymm_polarBilin.isRefl
  have hcomp : IsCompl W (LinearMap.BilinForm.orthogonal Q.polarBilin W) :=
    hW.isCompl_orthogonal
  apply QuadraticMap.nondegenerate_polar_iff.mp
  rw [QuadraticMap.polarBilin_restrict]
  apply Q.polarBilin.nondegenerate_restrict_of_disjoint_orthogonal hBsymm
  exact hcomp.symm.disjoint.mono_right
    (LinearMap.BilinForm.orthogonal_orthogonal_of_isCompl Q.polarBilin hBsymm hB.2 W hcomp).le

end Orthogonal

end QuadraticMap.Nondegenerate

namespace QuadraticMap

variable {K : Type*} [Field K] [AddCommGroup V] [Module K V]

end QuadraticMap

namespace QuadraticMap.Anisotropic

variable {R M P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P]

/-- An anisotropic quadratic map has trivial radical. -/
theorem radical_eq_bot {Q : QuadraticMap R M P} (hQ : Q.Anisotropic) : Q.radical = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  exact hQ v (QuadraticMap.mem_radical_iff'.mp hv).1

/-- An anisotropic quadratic map is nondegenerate when `2` is invertible. -/
theorem nondegenerate [Invertible (2 : R)] {Q : QuadraticMap R M P}
    (hQ : Q.Anisotropic) : Q.Nondegenerate :=
  QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hQ.radical_eq_bot

end QuadraticMap.Anisotropic

namespace QuadraticForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A regular quadratic form on a space of dimension at most one is anisotropic. -/
theorem anisotropic_of_finrank_le_one (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hV : Module.finrank K V ≤ 1) : Q.Anisotropic := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hV
  intro x hx
  obtain ⟨c, rfl⟩ := hv x
  by_contra hc
  have hc0 : c ≠ 0 := fun h => hc (by simp [h])
  have hQv : Q v = 0 := by
    rw [QuadraticMap.map_smul] at hx
    simpa [hc0] using hx
  have hrad : c • v ∈ Q.radical := by
    rw [QuadraticMap.mem_radical_iff']
    refine ⟨by simp [QuadraticMap.map_smul, hQv], fun n => ?_⟩
    obtain ⟨d, rfl⟩ := hv n
    simp [← add_smul, QuadraticMap.map_smul, hQv]
  rw [hQ.radical_eq_bot, Submodule.mem_bot] at hrad
  exact hc hrad

end QuadraticForm

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- The radical of the quadratic form of a symmetric bilinear form equals the kernel of the
bilinear form over a commutative ring in which `2` is invertible. -/
theorem BilinForm.radical_toQuadraticMap [Invertible (2 : R)] (B : LinearMap.BilinForm R M)
    (hB : B.IsSymm) :
    B.toQuadraticMap.radical = B.ker := by
  rw [QuadraticMap.radical_eq_ker_associated,
    QuadraticMap.associated_left_inverse (S := R) hB.eq]

end LinearMap

namespace TauCeti

variable {R V : Type*} [CommRing R] [IsDomain R] [Invertible (2 : R)] [AddCommGroup V]
  [Module R V]

/-- A form on a line spanned by a vector of nonzero value is nondegenerate. -/
theorem nondegenerate_of_span_singleton_eq_top {Q : QuadraticForm R V} {v : V}
    (hspan : Submodule.span R {v} = ⊤) (hv : Q v ≠ 0) : Q.Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_polarBilin,
    LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨c, rfl⟩ := (Submodule.span_singleton_eq_top_iff R v).mp hspan z
  have hpolar : QuadraticMap.polar Q (c • v) v = 0 := by
    simpa using congrArg (fun L : V →ₗ[R] R => L v) hz
  rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_self] at hpolar
  have hc : c = 0 := by simpa [(isUnit_of_invertible (2 : R)).ne_zero, hv] using hpolar
  rw [hc, zero_smul]

end TauCeti

/-! ### The regular part of a quadratic map -/

namespace QuadraticMap

section RegularPart

variable {R M N T P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup T] [Module R T] [AddCommGroup P] [Module R P]

end RegularPart

end QuadraticMap

namespace QuadraticForm

section PerfectField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

end PerfectField

universe u

variable {K : Type u} [Field K] [Invertible (2 : K)]

end QuadraticForm
