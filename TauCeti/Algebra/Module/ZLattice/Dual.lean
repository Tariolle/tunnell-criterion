/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Algebra.Module.ZLattice.Basic
public import TauCeti.Analysis.InnerProductSpace.Nondegenerate
import TauCeti.LinearAlgebra.Basis.RestrictScalars
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
For a `ℤ`-submodule `L` of a real inner product space `E`, the *dual lattice*

`L^∨ = {x ∈ E | ⟪x, y⟫ ∈ ℤ for all y ∈ L}`

is Mathlib's `BilinForm.dualSubmodule` of the inner product `innerₗ E`, with `ℤ` as
the ring of coefficients. This file names that submodule `ZLattice.dual` and develops the part of
its theory that holds in a finite-dimensional space: the dual of a full lattice is again a full
lattice (`ZLattice.dual` carries `DiscreteTopology` and `IsZLattice` instances), and taking the
dual twice gives back every discrete lattice, full or not (`ZLattice.dual_dual`).

Both facts come from the dual-basis description of Mathlib: the dual of the `ℤ`-span of an
`ℝ`-basis `b` is the `ℤ`-span of the basis dual to `b` for the inner product
(`ZLattice.dual_span_basis`), and a full lattice is the `ℤ`-span of an `ℝ`-basis. In particular the
`ℤ`-span of an orthonormal basis is its own dual (`ZLattice.dual_span_orthonormalBasis`), the
self-duality of `ℤⁿ ⊆ ℝⁿ`. A discrete lattice that does not span is full in its real span `K`, and
every vector orthogonal to `K` lies in `L^∨` (`ZLattice.mem_dual_of_mem_orthogonal_span`) together
with all its real multiples, so no vector outside `K` lies in the dual of `L^∨`.

The dual is antitone, and it commutes with pulling a lattice back along a linear isometry
equivalence (`ZLattice.dual_comap`), so every notion defined from it is an isometry invariant.
Along a general continuous linear equivalence `e` of complete spaces the dual is pulled back along
the adjoint of `e⁻¹` instead (`ZLattice.dual_comap_continuousLinearEquiv`): the dual of `A L` is
`(A⁻¹)ᵀ L^∨`, the transport of dual lattices under a linear change of variables.

Duals taken inside a subspace `K` are slices of the ambient dual. The dual of the orthogonal
projection `π(L)` of any lattice to `K`, taken inside `K`, is `L^∨ ∩ K`
(`ZLattice.dual_map_orthogonalProjectionOnto`), and so is the dual of `L` inside `K` when `L ⊆ K`
(`ZLattice.dual_comap_subtype_of_le`). In particular a discrete lattice `L` is full in its real span
`W`, and `L^∨ ∩ W` is its dual there, again a full lattice in `W`, although `L^∨` itself contains
`Wᗮ` and need not be discrete.

This is the dual lattice entering Poisson summation over a lattice, and the integrality,
evenness and unimodularity of a lattice in `TauCeti/Algebra/Module/ZLattice/Integral.lean` are
defined from it.

* `ZLattice.dual L`: the dual of `L : Submodule ℤ E` with respect to the inner product.
* `OrthonormalBasis.latticeEquiv` converts between integer coordinates and lattice vectors
  using `Module.Basis.restrictScalars`.
* `ZLattice.basisSpanOrthonormalBasis b`: an orthonormal basis `b` as a `ℤ`-basis of its
  `ℤ`-span.
* `ZLattice.dualComapEquiv L e`: the `ℤ`-linear equivalence `(e⁻¹ L)^∨ ≃ₗ[ℤ] L^∨` induced by a
  linear isometry equivalence `e`.

* `L^∨`: the dual lattice `ZLattice.dual L`, scoped in `ZLattice`.

* `ZLattice.mem_dual`: `x ∈ dual L` if and only if `⟪x, y⟫` is an integer for every `y ∈ L`.
* `ZLattice.dual_span_basis`: the dual of the `ℤ`-span of an `ℝ`-basis is the `ℤ`-span of its
  dual basis.
* `ZLattice.dual_span_orthonormalBasis`: the `ℤ`-span of an orthonormal basis is self-dual.
* `ZLattice.dual_span_singleton`: the dual of `c ℤ ⊆ ℝ` (`c ≠ 0`) is `c⁻¹ ℤ`.
* `ZLattice.dual_span_one_half`, `ZLattice.span_two_lt_span_one_half`,
  `ZLattice.dual_span_one_half_lt`: the dual of `½ ℤ ⊆ ℝ` is `2 ℤ`, strictly contained in `½ ℤ`.
* `ZLattice.dual_span_singleton_le_self_iff`, `ZLattice.dual_span_singleton_lt_self_iff`:
  criteria on `c : ℝ` for `(c ℤ)^∨ ≤ c ℤ` and `(c ℤ)^∨ < c ℤ`.
* `ZLattice.inf_dual_span_singleton_eq_bot_of_irrational_sq`: when `c²` is irrational, `c ℤ ⊆ ℝ`
  meets its dual `c⁻¹ ℤ` only at `0`.
* `ZLattice.mem_dual_of_mem_orthogonal_span`: a vector orthogonal to `L` lies in `L^∨`.
* `ZLattice.dual_dual`: the dual of the dual of a discrete lattice in a finite-dimensional space is
  the lattice itself.
* `ZLattice.span_eq_top_of_finite_quotient_smul_submoduleOf_dual`: a lattice in a
  finite-dimensional space with finite quotient `L^∨ ⧸ (cL ∩ L^∨)`, for some real `c`, spans the
  space.
* `ZLattice.dual_comap`: the dual commutes with pulling back along a linear isometry equivalence.
* `ZLattice.dual_comap_continuousLinearEquiv`: the dual of the pullback along a continuous linear
  equivalence `e` is the pullback of the dual along the adjoint of `e⁻¹`.
* `ZLattice.dual_map_orthogonalProjectionOnto`: the dual of the orthogonal projection of `L` to a
  subspace `K`, taken inside `K`, is `L^∨ ∩ K`.
* `ZLattice.dual_comap_subtype_of_le`: for `L ⊆ K`, the dual of `L` taken inside `K` is
  `L^∨ ∩ K`.
* `ZLattice.instDiscreteTopologyComapDualSpanSubtype`,
  `ZLattice.instIsZLatticeComapDualSpanSubtype`: for a discrete lattice `L` in a
  finite-dimensional space, `L^∨ ∩ span ℝ L` is a full lattice in `span ℝ L`.

* T. Horesh and Y. Karasik, *Equidistribution of primitive lattices in `ℝⁿ`*, Quart. J. Math. 74
  (2023), 1253–1294, DOI 10.1093/qmath/haad008, Proposition B.5, p.1291, with its pairing proof.
  This is the source of `ZLattice.dual_map_orthogonalProjectionOnto`.
-/

public section

open Module Submodule
open LinearMap (BilinForm)
open scoped RealInnerProductSpace

universe u

namespace ZLattice

variable {E : Type u} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The dual lattice of `L : Submodule ℤ E`: the vectors whose inner product with every vector of
`L` is an integer. It is Mathlib's `BilinForm.dualSubmodule` of the inner product. -/
noncomputable def dual (L : Submodule ℤ E) : Submodule ℤ E :=
  BilinForm.dualSubmodule (innerₗ E) L

@[inherit_doc] scoped notation:max L "^∨" => ZLattice.dual L

theorem dual_def (L : Submodule ℤ E) : dual L = BilinForm.dualSubmodule (innerₗ E) L :=
  (rfl)

/-- A vector lies in the dual lattice exactly when its inner product with every vector of `L` is
an integer. -/
@[simp]
theorem mem_dual {L : Submodule ℤ E} {x : E} : x ∈ dual L ↔ ∀ y ∈ L, ∃ m : ℤ, ⟪x, y⟫ = m := by
  simp only [dual_def, BilinForm.mem_dualSubmodule, Submodule.mem_one, innerₗ_apply_apply,
    algebraMap_int_eq, eq_intCast, eq_comm]

/-- `L` lies in the dual of `M` if and only if `M` lies in the dual of `L`: both say that `L` and
`M` pair integrally. -/
theorem le_dual_comm {L M : Submodule ℤ E} : L ≤ dual M ↔ M ≤ dual L := by
  have h : BilinForm.flip (innerₗ E) = innerₗ E := flip_innerₗ E
  rw [dual_def, dual_def, ← BilinForm.le_flip_dualSubmodule, h]

/-- Every lattice is contained in the dual of its dual. Equality holds for a discrete lattice in a
finite-dimensional space, `dual_dual`. -/
theorem le_dual_dual (L : Submodule ℤ E) : L ≤ dual (dual L) :=
  le_dual_comm.mpr le_rfl

/-- A vector orthogonal to a lattice lies in its dual lattice, its inner products with the lattice
being `0`. -/
theorem mem_dual_of_mem_orthogonal_span {L : Submodule ℤ E} {x : E}
    (hx : x ∈ (span ℝ (L : Set E))ᗮ) : x ∈ dual L :=
  mem_dual.mpr fun _ hy ↦ ⟨0, by
    rw [Submodule.inner_left_of_mem_orthogonal (subset_span hy) hx, Int.cast_zero]⟩

/-- The dual of the `ℤ`-span of an `ℝ`-basis is the `ℤ`-span of the dual basis for the inner
product. -/
theorem dual_span_basis {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι ℝ E) :
    dual (span ℤ (Set.range b)) =
      span ℤ (Set.range (BilinForm.dualBasis (innerₗ E) TauCeti.nondegenerate_inner b)) :=
  BilinForm.dualSubmodule_span_of_basis (innerₗ E) TauCeti.nondegenerate_inner b

/-- An orthonormal basis `b` is a `ℤ`-basis of its `ℤ`-span `ℤ b`. -/
noncomputable def basisSpanOrthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) : Basis ι ℤ (span ℤ (Set.range b)) :=
  (b.toBasis.restrictScalars ℤ).map (LinearEquiv.ofEq _ _ (by rw [b.coe_toBasis]))

section

variable {ι : Type*} [Fintype ι]

/-- The linear equivalence from integer coordinates to the lattice spanned by `o`. -/
noncomputable def _root_.OrthonormalBasis.latticeEquiv (o : OrthonormalBasis ι ℝ E) :
    (ι → ℤ) ≃ₗ[ℤ] Submodule.span ℤ (Set.range o.toBasis) :=
  (o.toBasis.restrictScalars ℤ).equivFun.symm

/-- The lattice equivalence is the inverse coordinate map of the restricted basis. -/
theorem _root_.OrthonormalBasis.latticeEquiv_def (o : OrthonormalBasis ι ℝ E) :
    o.latticeEquiv = (o.toBasis.restrictScalars ℤ).equivFun.symm := (rfl)

/-- The real coordinates of an integer lattice vector are its integer coordinates cast to `ℝ`. -/
@[simp↓]
theorem _root_.OrthonormalBasis.repr_latticeEquiv (o : OrthonormalBasis ι ℝ E)
    (n : ι → ℤ) (i : ι) : o.repr (o.latticeEquiv n : E) i = (n i : ℝ) := by
  rw [← o.coe_toBasis_repr_apply, o.latticeEquiv_def, Basis.repr_restrictScalars_equivFun_symm,
    eq_intCast]

end

/-- The `ℤ`-span of an orthonormal basis is its own dual. -/
@[simp]
theorem dual_span_orthonormalBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    dual (span ℤ (Set.range b)) = span ℤ (Set.range b) := by
  classical
  have hb :
      BilinForm.dualBasis (innerₗ E) TauCeti.nondegenerate_inner b.toBasis = ⇑b := by
    rw [BilinForm.dualBasis_eq_iff]
    intro i j
    rw [innerₗ_apply_apply, OrthonormalBasis.coe_toBasis, b.inner_eq_ite]
    simp only [eq_comm]
  rw [← b.coe_toBasis, dual_span_basis, hb, b.coe_toBasis]

/-- The dual of the pullback of a lattice along a continuous linear equivalence `e` is the
pullback of the dual along the adjoint of `e⁻¹`. Read through images, the dual of `A L` is
`(A⁻¹)ᵀ L^∨` for a linear automorphism `A`. -/
@[simp]
theorem dual_comap_continuousLinearEquiv [CompleteSpace E] [CompleteSpace F] (L : Submodule ℤ E)
    (e : F ≃L[ℝ] E) :
    dual (ZLattice.comap ℝ L e.toLinearMap) =
      ZLattice.comap ℝ (dual L) (ContinuousLinearMap.adjoint (e.symm : E →L[ℝ] F)).toLinearMap := by
  ext x
  simp only [mem_comap, mem_dual, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv,
    ContinuousLinearMap.coe_coe]
  refine ⟨fun h y hy ↦ ?_, fun h z hz ↦ ?_⟩
  · obtain ⟨m, hm⟩ := h (e.symm y) (by simpa using hy)
    exact ⟨m, by rwa [ContinuousLinearMap.adjoint_inner_left]⟩
  · obtain ⟨m, hm⟩ := h (e z) hz
    exact ⟨m, by simpa [ContinuousLinearMap.adjoint_inner_left] using hm⟩

section Subspace

variable (K : Submodule ℝ E)

/-- For a lattice `L` contained in a subspace `K`, the dual of `L` taken inside `K` is the
ambient dual `L^∨` intersected with `K`. -/
theorem dual_comap_subtype_of_le {L : Submodule ℤ E} (h : L ≤ K.restrictScalars ℤ) :
    dual (ZLattice.comap ℝ L K.subtype) = ZLattice.comap ℝ (dual L) K.subtype := by
  ext x
  simp only [mem_comap, mem_dual, Submodule.coe_subtype, Submodule.coe_inner]
  exact ⟨fun hx y hy ↦ hx ⟨y, h hy⟩ hy, fun hx y hy ↦ hx y hy⟩

end Subspace

section FiniteDimensional

variable [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

instance : DiscreteTopology (dual L) := by
  obtain ⟨ι, _, _, b, rfl⟩ := exists_basis_span_eq ℝ L
  rw [dual_span_basis]
  infer_instance

instance : IsZLattice ℝ (dual L) where
  span_top := by
    obtain ⟨ι, _, _, b, rfl⟩ := exists_basis_span_eq ℝ L
    rw [dual_span_basis]
    exact ZSpan.span_top _

omit [IsZLattice ℝ L] in
/-- The dual of the dual of a discrete lattice in a finite-dimensional space is the lattice. -/
@[simp]
theorem dual_dual : dual (dual L) = L := by
  -- The lattice is full in its real span `K`, where the dual-basis description applies.
  set K := span ℝ (L : Set E)
  let L' : Submodule ℤ K := ZLattice.comap ℝ L K.subtype
  have key : dual (dual L') = L' := by
    obtain ⟨ι, _, _, b, hb⟩ := exists_basis_span_eq ℝ L'
    rw [← hb]
    exact BilinForm.dualSubmodule_dualSubmodule_of_basis (innerₗ K)
      TauCeti.nondegenerate_inner TauCeti.isSymm_innerₗ b
  refine le_antisymm (fun y hy ↦ ?_) (le_dual_dual L)
  replace hy := mem_dual.mp hy
  -- `y` lies in `K`: a vector `u` orthogonal to `K` lies in `L^∨` with all its real multiples.
  have hyK : y ∈ K := by
    rw [← Submodule.orthogonal_orthogonal K, Submodule.mem_orthogonal]
    intro u hu
    by_contra h0
    obtain ⟨m, hm⟩ := hy ((2 * inner ℝ u y)⁻¹ • u)
      (mem_dual_of_mem_orthogonal_span (Submodule.smul_mem _ _ hu))
    rw [real_inner_smul_right, real_inner_comm u y] at hm
    have : (m : ℝ) * 2 = 1 := by
      rw [← hm]
      field_simp
    have : m * 2 = 1 := by exact_mod_cast this
    omega
  -- Then `y` lies in `dual (dual L') = L'`, since `L'^∨ = L^∨ ∩ K`.
  have hyL : (⟨y, hyK⟩ : K) ∈ L' := by
    rw [← key, mem_dual]
    intro z hz
    rw [dual_comap_subtype_of_le K subset_span] at hz
    obtain ⟨m, hm⟩ := hy z hz
    exact ⟨m, by simpa using hm⟩
  simpa using (ZLattice.mem_comap ℝ L K.subtype).mp hyL

end FiniteDimensional

section RealSpan

variable [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]

end RealSpan

section Span

open scoped Pointwise

variable {L : Submodule ℤ E}

/-- A lattice in a finite-dimensional space with finite quotient `L^∨ ⧸ (cL ∩ L^∨)` (the quotient
by `cL` is taken through `submoduleOf`), for some real `c`, spans: the orthogonal complement of its
span lies in `L^∨` and meets `cL` only in `0`, so it would inject into the quotient. For `c = 1` the
quotient is the discriminant group `L^∨ ⧸ (L ∩ L^∨)`. -/
theorem span_eq_top_of_finite_quotient_smul_submoduleOf_dual [FiniteDimensional ℝ E] (c : ℝ)
    [Finite (dual L ⧸ (c • L).submoduleOf (dual L))] : span ℝ (L : Set E) = ⊤ := by
  by_contra h
  set K := span ℝ (L : Set E)
  have : Nontrivial Kᗮ :=
    Submodule.nontrivial_iff_ne_bot.mpr (by rwa [Ne, Submodule.orthogonal_eq_bot_iff])
  have : Infinite Kᗮ := Module.Free.infinite ℝ _
  have : Infinite (dual L ⧸ (c • L).submoduleOf (dual L)) := Infinite.of_injective
    (fun w : Kᗮ ↦ Submodule.Quotient.mk ⟨w, mem_dual_of_mem_orthogonal_span w.property⟩) fun a b hab
        ↦ by
    rw [Submodule.Quotient.eq, submoduleOf, Submodule.mem_comap, subtype_apply,
      mem_smul_pointwise_iff_exists] at hab
    obtain ⟨l, hl, hlab⟩ := hab
    -- `a - b = c • l` lies both in `K` and in `Kᗮ`, so it vanishes.
    have hK : (a : E) - b ∈ K := by
      simpa [hlab] using K.smul_mem c (subset_span hl : l ∈ K)
    have h0 := Submodule.inner_right_of_mem_orthogonal hK (sub_mem a.property b.property)
    rw [inner_self_eq_zero, sub_eq_zero] at h0
    exact Subtype.ext h0
  exact not_finite (dual L ⧸ (c • L).submoduleOf (dual L))

end Span

end ZLattice
