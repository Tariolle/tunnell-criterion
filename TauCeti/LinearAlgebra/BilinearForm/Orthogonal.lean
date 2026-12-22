/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.PerfectPairing.Restrict
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
import Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
This file records facts about the orthogonal complement `LinearMap.BilinForm.orthogonal`
that Mathlib lacks. Adjoining a vector `x` whose self-pairing is a non-zero-divisor dividing all
its pairings (over a field: a non-isotropic vector) to an orthogonal basis of the orthogonal
complement of `x` gives an orthogonal basis of the whole module, for a reflexive form; this is the
inductive step of every diagonalization argument, over a field as over a valuation ring.
Over a field in which `2` is invertible, a prescribed anisotropic vector or orthogonal pair
extends to an orthogonal basis; no regularity of the ambient form is needed. Three mutually
orthogonal anisotropic vectors also supply anisotropic vectors in the intersections of
orthogonal complements used to compare bases.
Adjoining an orthogonal vector whose self-pairing is a right non-zero-divisor to a left-separating
subspace of a reflexive bilinear space produces a nondegenerate restriction; this is the
structural step used when a Cartan--Dieudonne argument enlarges a fixed subspace.

* `LinearMap.BilinForm.iSupIndep_of_restrict_separatingRight`: pairwise orthogonal submodules on
  which the form is right-separating are independent.
* `LinearMap.BilinForm.eq_bot_of_le_orthogonal` and
  `LinearMap.BilinForm.sSupIndep_of_pairwise_le_orthogonal`: for an anisotropic form, a
  self-orthogonal submodule is zero and pairwise orthogonal submodules are independent.
* `LinearMap.BilinForm.apply_eq_zero_of_mem_span`: the spans of two mutually orthogonal sets of
  vectors are orthogonal.
* `LinearMap.BilinForm.mem_orthogonal_span_pair_iff`: orthogonality to the span of two vectors.
* `LinearMap.BilinForm.Nondegenerate.exists_apply_ne_zero`,
  `LinearMap.BilinForm.Nondegenerate.exists_apply_ne_zero_and_apply_ne_zero`,
  `LinearMap.BilinForm.Nondegenerate.exists_forall_apply_eq` and
  `LinearMap.BilinForm.Nondegenerate.eq_sum_apply_smul`: a nonzero vector pairs nontrivially with
  some vector, two nonzero vectors pair nontrivially with a common vector, prescribed pairings with
  a linearly independent family are realized, and vectors expand in a pair of dual families.
* `LinearMap.BilinForm.apply_eq_zero_of_mem_biSup`: in a pairwise orthogonal family, the sums over
  disjoint sets of indices are orthogonal.
* `LinearMap.BilinForm.iIsOrtho.apply_sum_sum`: the self-pairing of the sum of a finite
  orthogonal family is the sum of the self-pairings.
* `LinearMap.BilinForm.iIsOrtho.isSymm`: a form with an orthogonal basis is symmetric.
* `LinearMap.BilinForm.iIsOrtho.apply_eq_zero_of_mem_span_image_fiber`: the spans of the members
  of an orthogonal family in distinct fibers of a map are orthogonal.
* `LinearMap.BilinForm.equivalent_of_isInternal`: orthogonal internal direct sums of isometric
  forms are isometric.
* `LinearMap.BilinForm.exists_forall_restrict_eq_of_isInternal`: forms on the summands of an
  internal direct sum are the restrictions of a form for which the summands are orthogonal.
* `LinearMap.BilinForm.map_subtype_ker_restrict_eq_inf_orthogonal`: the radical of the
  restriction of a reflexive form to `W` is `W ⊓ W^⊥`.
* `LinearMap.BilinForm.IsRefl.polar_toQuadraticMap_eq_zero_of_mem_orthogonal`: for a reflexive
  form, `W` and `W^⊥` are orthogonal for the polar of the associated quadratic map.
* `LinearMap.BilinForm.mem_map_subtype_ker_restrict_iff`,
  `LinearMap.BilinForm.map_subtype_ker_restrict_sup` and
  `LinearMap.BilinForm.finrank_ker_restrict_sup`: the kernel of a restricted form, and its
  invariance under adjoining an orthogonal summand on which the form is anisotropic; this is the
  nullity half of the finite reduction for the Morse index theorem, whose index half is
  `LinearMap.BilinForm.negativeIndexOn_sup_eq_left`.
* `LinearMap.BilinForm.IsRefl.exists_orthogonal_basis_of_orthogonal_span_singleton`: an
  orthogonal basis of `x^⊥` extends by `x` to an orthogonal basis of the whole space.
* `LinearMap.BilinForm.IsSymm.exists_orthogonal_basis_apply_zero_eq` and
  `LinearMap.BilinForm.IsSymm.exists_orthogonal_basis_apply_zero_one_eq`: extend a prescribed
  anisotropic vector or orthogonal pair to an orthogonal basis.
* `LinearMap.BilinForm.exists_apply_self_ne_zero_isOrtho_pair`: find an anisotropic vector
  orthogonal to a given vector and to one member of an anisotropic orthogonal triple.
* `LinearMap.BilinForm.restrict_nondegenerate_sup_span_singleton`: adjoining an orthogonal vector
  to a left-separating subspace produces a nondegenerate restriction.
* `LinearMap.BilinForm.isCompl_orthogonal_of_flip_restrict_bijective`: a perfect flipped
  restriction splits a bilinear module over a commutative ring.
* `LinearMap.BilinForm.isCompl_orthogonal_of_restrict_bijective`: a perfect symmetric
  restriction splits a bilinear module over a commutative ring.
* `LinearMap.BilinForm.map_dualAnnihilator_toPerfPair_symm`: identify a dual annihilator with
  the orthogonal complement under a symmetric perfect pairing.
* `LinearMap.BilinForm.IsRefl.isInternal_orthogonal_finCons`: adjoin an orthogonal summand
  to an internal orthogonal decomposition of its complement.
* `LinearMap.BilinForm.isPerfPair_restrict_of_isCompl_orthogonal`: a symmetric perfect pairing
  remains perfect on a submodule complementary to its orthogonal complement.
* `LinearMap.BilinForm.orthogonal_orthogonal_of_isCompl`: double orthogonality for an
  orthogonally split submodule over a commutative semiring.
* `LinearMap.BilinForm.isCompl_span_singleton_orthogonal_of_dvd`: a vector whose self-pairing is
  a non-zero-divisor dividing all its pairings splits off.
* `LinearMap.BilinForm.isCompl_span_singleton_orthogonal_of_isUnit`: a vector with unit
  self-pairing splits off.
* `LinearMap.BilinForm.eq_of_apply_eq_of_forall_ker_orthogonal`: for an anisotropic form, a vector
  of a submodule orthogonal to the kernel of a linear map on it is determined by its image.
* `LinearMap.BilinForm.IsAlt.sup_span_singleton_le_orthogonal`: adjoining an orthogonal vector
  to an isotropic submodule preserves isotropy for an alternating form.
* `LinearMap.BilinForm.IsAlt.linearIndependent_pair_of_mem_nonZeroDivisors`: two vectors whose
  value under an alternating form is a non-zero-divisor are linearly independent.
* `LinearMap.BilinForm.IsAlt.isCompl_span_pair_orthogonal_of_dvd`: a pair `e, f` whose value
  `B e f` is a non-zero-divisor dividing every `B e u` and `B f u` spans an orthogonal direct
  summand.
* `LinearMap.BilinForm.IsAlt.isCompl_span_pair_orthogonal` and
  `LinearMap.BilinForm.IsAlt.finrank_orthogonal_span_pair_add_two`: a hyperbolic pair of an
  alternating form spans a complement of its orthogonal complement, which has codimension two.
* `LinearMap.BilinForm.restrict_nondegenerate_iff_disjoint_orthogonal`: for a reflexive form, a
  restriction is nondegenerate exactly when the submodule meets its orthogonal complement in zero,
  in any dimension.
* `LinearMap.BilinForm.IsRefl.orthogonal_eq_ker_of_sup_eq_top`: a submodule spanning the ambient
  module together with the kernel of a reflexive form has orthogonal complement equal to the kernel.
* `LinearMap.BilinForm.IsRefl.nondegenerate_restrict_of_isCompl_ker`: a reflexive form is
  nondegenerate on every complement of its kernel.
* `LinearMap.IsRefl.apply_add_add_of_mem`: a reflexive form splits on `W + W^⊥`.
* `Submodule.map_comap_orthogonalBilin_of_isometry` and
  `Submodule.finrank_inf_orthogonalBilin_eq_of_isometry`: a linear isomorphism of subspaces
  carrying one form to the other, up to an injective map of values, matches the radicals
  `W ∩ W^⊥` of the restricted forms.
* `LinearMap.BilinForm.finrank_le_finrank_add_finrank_orthogonal` and
  `LinearMap.BilinForm.finrank_le_two_mul_finrank_of_orthogonal_le`: dimension lower bounds for
  orthogonal complements of an arbitrary bilinear form.
* `LinearMap.BilinForm.two_mul_finrank_le_finrank_of_le_orthogonal`: a totally isotropic subspace
  of a nondegenerate bilinear space has at most half the ambient dimension.
* `LinearMap.two_mul_finrank_le_finrank_of_apply_eq_zero_of_injective`: the same bound for a
  subspace on which an injective bilinear map with values in a line vanishes.
* `LinearMap.mem_of_apply_eq_zero_of_two_mul_finrank_eq`: such a subspace of exactly half the
  dimension is its own orthogonal.

* J.-P. Serre, *A Course in Arithmetic*, Chapter IV, §1.3 (orthogonal bases).
-/

public section

namespace LinearMap.BilinForm

variable {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]

end LinearMap.BilinForm

namespace LinearMap.BilinForm

variable {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]

end LinearMap.BilinForm

namespace LinearMap.BilinForm

open Module

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- A submodule with perfect flipped restricted pairing is complementary to its right orthogonal
complement. -/
theorem isCompl_orthogonal_of_flip_restrict_bijective
    (B : LinearMap.BilinForm R M) (S : Submodule R M)
    (h : Function.Bijective (B.flip.restrict S)) :
    IsCompl S (B.orthogonal S) := by
  let e : S ≃ₗ[R] Module.Dual R S :=
    LinearEquiv.ofBijective (B.flip.restrict S) h
  let p : M →ₗ[R] S := e.symm.toLinearMap.comp (B.flip.domRestrict₂ S)
  have hp : ∀ y : S, p y = y := by
    intro y
    apply e.injective
    ext z
    simp [p, e, LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict₂_apply, LinearMap.BilinForm.flip_apply]
  have hker : LinearMap.ker p = B.orthogonal S := by
    ext x
    rw [LinearMap.mem_ker, ← e.map_eq_zero_iff]
    have hpx : e (p x) = B.flip.domRestrict₂ S x := by simp [p]
    rw [hpx]
    constructor
    · intro hx
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro y hy
      have hy' := congrArg (fun f : Module.Dual R S ↦ f ⟨y, hy⟩) hx
      simpa [LinearMap.domRestrict₂_apply, LinearMap.BilinForm.flip_apply] using hy'
    · intro hx
      ext y
      exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hx) y y.property
  rw [← hker]
  exact LinearMap.isCompl_of_proj hp

/-- A submodule with perfect symmetric restricted pairing is complementary to its orthogonal
complement. -/
theorem isCompl_orthogonal_of_restrict_bijective
    (B : LinearMap.BilinForm R M) (S : Submodule R M) (hB : (B.restrict S).IsSymm)
    (h : Function.Bijective (B.restrict S)) :
    IsCompl S (B.orthogonal S) := by
  have hflip : B.flip.restrict S = B.restrict S := by
    ext x y
    simpa [LinearMap.BilinForm.restrict_apply, LinearMap.BilinForm.flip_apply] using
      (hB.eq y x)
  exact B.isCompl_orthogonal_of_flip_restrict_bijective S (hflip ▸ h)

/-- For a right-separating reflexive form, a submodule complementary to its orthogonal complement
equals its double orthogonal complement, over an arbitrary commutative semiring. -/
theorem orthogonal_orthogonal_of_isCompl {R : Type u} {M : Type v}
    [CommSemiring R] [AddCommMonoid M] [Module R M] (B : LinearMap.BilinForm R M)
    (hB : B.IsRefl) (hsep : B.SeparatingRight) (S : Submodule R M)
    (hS : IsCompl S (B.orthogonal S)) : B.orthogonal (B.orthogonal S) = S := by
  apply le_antisymm _ (le_orthogonal_orthogonal hB)
  intro x hx
  obtain ⟨s, hs, t, ht, rfl⟩ :=
    Submodule.mem_sup.mp (hS.sup_eq_top ▸ Submodule.mem_top (x := x))
  have ht0 : t = 0 := hsep t fun y ↦ by
    obtain ⟨s', hs', t', ht', rfl⟩ :=
      Submodule.mem_sup.mp (hS.sup_eq_top ▸ Submodule.mem_top (x := y))
    have h := hx t' ht'
    have hst' : B s t' = 0 := ht' s hs
    have ht't : B t' t = 0 := by simpa [hB.eq_zero hst'] using h
    simp [ht s' hs', ht't]
  simpa [ht0] using hs

section HyperbolicPair

open Submodule

variable {B : LinearMap.BilinForm R M}

/-- Two vectors whose value under an alternating form is a non-zero-divisor are linearly
independent. -/
theorem IsAlt.linearIndependent_pair_of_mem_nonZeroDivisors (hB : B.IsAlt) {e f : M}
    (hd : B e f ∈ nonZeroDivisors R) : LinearIndependent R ![e, f] :=
  -- The Gram matrix of `![e, f]` is `B e f • !![0, 1; -1, 0]`, of determinant `1`.
  linearIndependent_of_isUnit_det (B := B) hd (G := !![0, 1; -1, 0])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [hB.self_eq_zero, ← hB.neg_eq e f])
    (by simp)

/-- **A pair whose value divides its pairings splits off orthogonally.** If `B e f` is a
non-zero-divisor dividing every `B e u` and every `B f u`, then the span of `e` and `f` and its
orthogonal complement are complementary. The component of `u` in the orthogonal complement is
`u + b • e - a • f`, where `B e u = B e f * a` and `B f u = B e f * b`. When `B e f = -1` (that
is, `B f e = 1`) this is `LinearMap.BilinForm.IsAlt.isCompl_span_pair_orthogonal`. -/
theorem IsAlt.isCompl_span_pair_orthogonal_of_dvd (hB : B.IsAlt) {e f : M}
    (hd : B e f ∈ nonZeroDivisors R) (hdvd : ∀ u, B e f ∣ B e u ∧ B e f ∣ B f u) :
    IsCompl (span R {e, f}) (B.orthogonal (span R {e, f})) := by
  have hfe : B f e = -B e f := (hB.neg_eq e f).symm
  refine ⟨disjoint_iff_inf_le.2 fun v ⟨hv, hv'⟩ => ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun u _ => ?_)⟩
  · obtain ⟨a, b, rfl⟩ := mem_span_pair.1 hv
    obtain ⟨he, hf⟩ : B e (a • e + b • f) = 0 ∧ B f (a • e + b • f) = 0 := by
      simpa [orthogonal] using hv'
    simp only [map_add, map_smul, smul_eq_mul, hB.self_eq_zero, hfe, mul_zero, zero_add,
      add_zero, mul_neg, neg_eq_zero] at he hf
    rw [mem_nonZeroDivisors_iff_right.1 hd a hf, mem_nonZeroDivisors_iff_right.1 hd b he,
      zero_smul, zero_smul, add_zero]
    exact zero_mem _
  · obtain ⟨a, ha⟩ := (hdvd u).1
    obtain ⟨b, hb⟩ := (hdvd u).2
    refine mem_sup.2 ⟨a • f - b • e, sub_mem (smul_mem _ _ (subset_span (by simp)))
      (smul_mem _ _ (subset_span (by simp))), u + b • e - a • f, ?_, by abel⟩
    refine mem_orthogonal_iff.2 fun n hn => ?_
    obtain ⟨s, t, rfl⟩ := mem_span_pair.1 hn
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hB.self_eq_zero, hfe, ha, hb]
    ring

variable (hB : B.IsAlt) {e f : M} (hfe : B f e = 1)
include hB hfe

/-- If `B f e = 1` for an alternating form, then `B e f = -1`. -/
theorem IsAlt.apply_eq_neg_one_of_apply_eq_one : B e f = -1 := by rw [← hB.neg_eq, hfe]

/-- Two vectors pairing to `1` under an alternating form are linearly independent. -/
theorem IsAlt.linearIndependent_pair_of_apply_eq_one : LinearIndependent R ![e, f] :=
  hB.linearIndependent_pair_of_mem_nonZeroDivisors <| by
    rw [hB.apply_eq_neg_one_of_apply_eq_one hfe]
    exact isUnit_neg_one.mem_nonZeroDivisors

/-- The projection `u ↦ u - B f u • e + B e u • f` lands in the orthogonal complement of the span
of the hyperbolic pair `e, f`. -/
theorem IsAlt.sub_smul_add_smul_mem_orthogonal_span_pair (u : M) :
    u - B f u • e + B e u • f ∈ B.orthogonal (span R {e, f}) := by
  simp [orthogonal, hfe, hB.apply_eq_neg_one_of_apply_eq_one hfe, hB.self_eq_zero]

/-- The span of a hyperbolic pair `e, f` and its orthogonal complement are complementary: the
span carries a nondegenerate form, so no nondegeneracy of the ambient form is needed. -/
theorem IsAlt.isCompl_span_pair_orthogonal :
    IsCompl (span R {e, f}) (B.orthogonal (span R {e, f})) := by
  have hu : IsUnit (B e f) := by
    rw [hB.apply_eq_neg_one_of_apply_eq_one hfe]
    exact isUnit_neg_one
  exact hB.isCompl_span_pair_orthogonal_of_dvd hu.mem_nonZeroDivisors fun _ => ⟨hu.dvd, hu.dvd⟩

end HyperbolicPair

end LinearMap.BilinForm

namespace LinearMap.BilinForm

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {B : LinearMap.BilinForm K V}

/-- The orthogonal complement of the span of a hyperbolic pair has codimension two. -/
theorem IsAlt.finrank_orthogonal_span_pair_add_two (hB : B.IsAlt) {e f : V} (hfe : B f e = 1) :
    finrank K (B.orthogonal (Submodule.span K {e, f})) + 2 = finrank K V := by
  have h := Submodule.finrank_add_eq_of_isCompl (hB.isCompl_span_pair_orthogonal hfe)
  have hU : finrank K (Submodule.span K {e, f}) = 2 := by
    rw [← Matrix.range_cons_cons_empty e f ![], finrank_span_eq_card
      (hB.linearIndependent_pair_of_apply_eq_one hfe), Fintype.card_fin]
  omega

variable [Invertible (2 : K)]

end LinearMap.BilinForm

namespace Submodule

section Isometry

variable {R M M' Q Q' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] [AddCommGroup Q] [Module R Q] [AddCommGroup Q'] [Module R Q']
  {B : M →ₗ[R] M →ₗ[R] Q} {B' : M' →ₗ[R] M' →ₗ[R] Q'} {W : Submodule R M} {W' : Submodule R M'}
  {c : Q →ₗ[R] Q'}

end Isometry

end Submodule

namespace LinearMap

end LinearMap

namespace LinearMap.BilinForm

variable {K V : Type*} [CommRing K] [IsDomain K] [NeZero (2 : K)]
  [AddCommGroup V] [Module K V]

end LinearMap.BilinForm
