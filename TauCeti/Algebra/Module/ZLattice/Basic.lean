/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
import TauCeti.Algebra.Module.ZLattice.BaseChange
import TauCeti.LinearAlgebra.Basis.RestrictScalars
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
This file records geometric properties of the standard fundamental domain associated to a basis.
Its convexity makes lattice cells preconnected, so cells crossing the boundary of a set can be
detected by their intersection with the frontier in lattice-point counting arguments.

The coordinates of a real basis `b` carry any additive Haar measure `μ` to Lebesgue measure on
`ι → ℝ`, scaled by the measure of the fundamental domain of `b`
(`Module.Basis.addHaar_eq_measure_fundamentalDomain_mul_volume_image`). Scaling a basis scales
its fundamental domain, so every nontrivial finite-dimensional real space is tiled by the lattice
translates of a bounded convex cell of arbitrarily large measure
(`TauCeti.exists_isAddFundamentalDomain_convex_le_measure`); such tilings turn estimates on one
cell, with constants depending only on its measure and diameter, into estimates on the whole space.

It also records basic facts about lattices: a full lattice is the `ℤ`-span of a basis of
the ambient space, and membership in the pull-back `ZLattice.comap` of a lattice is membership of
the image. The pull-back `L ∩ V` of a discrete subgroup to a subspace `V` is again discrete, and
so is the pull-back of a discrete subgroup or of a full lattice along a linear isometry
equivalence; precomposing a linear map with a linear equivalence likewise preserves discreteness
and fullness of its range. A discrete subgroup containing a full lattice is a full lattice, and so
is a discrete subgroup of finite index in one (`IsZLattice.of_relIndex_ne_zero`). At most `dim E`
vectors whose integer span contains a full lattice are linearly independent
(`IsZLattice.linearIndependent_of_le_span`).

For a finite index type `d`, the integer vectors `d → ℤ` are the standard lattice
`ℤ^d ⊆ ℝ^d`, so sums over them can be read as sums over that lattice
(`TauCeti.summable_pi_int_iff_summable_span`).

* `ZLattice.isAddFundamentalDomain_op`: a lattice basis parallelepiped is a fundamental domain
  for right translations.
* `ZSpan.convex_fundamentalDomain`: the fundamental domain of a real basis is convex.
* `ZSpan.eq_of_sub_mem_fundamentalDomain`: two integer-span translates placing a point in the
  fundamental domain are equal.
* `ZSpan.fundamentalDomain_pi_basis`: the fundamental domain of a product basis is the product of
  the fundamental domains.
* `Module.Basis.addHaar_eq_measure_fundamentalDomain_mul_volume_image`: `μ s` is the measure of
  the fundamental domain of `b` times the Lebesgue measure of the coordinate image of `s`.
* `TauCeti.exists_isAddFundamentalDomain_convex_le_measure`: a finite-dimensional real space is
  tiled by the lattice translates of a bounded convex cell of arbitrarily large measure.
* `Module.Basis.mem_span_basisFun_iff`: a point of `ℝ^ι` lies in the standard lattice `ℤ^ι`
  exactly when it is the coordinate vector of an element of `Λ` in a `ℤ`-basis of `Λ`.
* `Module.Basis.ofZLatticeBasis_restrictScalars`: the real basis of the lattice `span ℤ (range b)`
  given by its `ℤ`-basis `b.restrictScalars ℤ` is `b`.
* `TauCeti.summable_pi_int_iff_summable_span`: for a finite index type `d`, summability over
  the integer vectors `d → ℤ` is summability over the standard lattice `ℤ^d ⊆ ℝ^d`.
* `ZLattice.exists_basis_span_eq`: a full lattice is the `ℤ`-span of a basis of the ambient space.
* `ZLattice.module_free_and_finite_of_injective`: the source of an injective linear map whose
  range is a full lattice is a free `ℤ`-module of finite rank.
* `ZLattice.mem_comap`: `x ∈ ZLattice.comap K L e` if and only if `e x ∈ L`.
* `ZLattice.comap_restrictScalars`: the pull-back along `e` does not depend on the field of scalars.
* `ZLattice.instDiscreteTopologyComapSubtype`: the restriction `L ∩ V` of a discrete subgroup `L`
  to a subspace `V` is discrete.
* `ZLattice.instIsZLatticeComapSpanSubtype`: a discrete subgroup is a full lattice in its span.
* `ZLattice.instDiscreteTopologyComapLinearIsometryEquiv`,
  `ZLattice.instIsZLatticeComapLinearIsometryEquiv`: the pull-back of a discrete subgroup, or of a
  full lattice, along a linear isometry equivalence is again one.
* `ZLattice.instDiscreteTopologyRangeCompEquiv`, `ZLattice.instIsZLatticeRangeCompEquiv`:
  precomposing a linear map with a linear equivalence preserves discreteness and fullness of its
  range.
* `ZLattice.finiteDimensional_of_isZLattice`: a finitely generated full lattice in a normed
  space over a normed field forces the space to be finite-dimensional.
* `ZLattice.det_eq_intCast_det_restrict`: if a real linear map `f` maps a full lattice `L` into
  itself, `det f` is the integer determinant of its restriction to `L`.
* `ZLattice.discreteTopology_of_norm_sq_mem_int_mul`: a lattice whose squared norms are all
  multiples of a positive constant `c` by integers is discrete.
* `IsZLattice.of_le`: a discrete subgroup containing a full lattice is a full lattice.
* `IsZLattice.linearIndependent_of_le_span`: at most `dim E` vectors whose integer span contains a
  full lattice are linearly independent.
* `ZLattice.instDiscreteTopologySpanSingleton`: the `ℤ`-span of a single vector in a real normed
  space is discrete.
* `AddMonoidHom.exists_continuousLinearMap_eq_on_lattice`: an additive homomorphism from a full
  lattice into a real topological vector space extends to a continuous `ℝ`-linear map.
-/

public section

open MeasureTheory Module Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- The coordinates of a real basis `b` carry an additive Haar measure `μ` to Lebesgue measure on
`ι → ℝ`, scaled by the measure of the fundamental domain of `b`: every set `s` has
`μ s = μ (fundamentalDomain b) * volume (b.equivFun '' s)`. -/
theorem _root_.Module.Basis.addHaar_eq_measure_fundamentalDomain_mul_volume_image [Fintype ι]
    [MeasurableSpace E] [BorelSpace E] (b : Basis ι ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure]
    (s : Set E) :
    μ s = μ (ZSpan.fundamentalDomain b) * volume (b.equivFun '' s) := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  set φ := b.equivFun
  have hφ : MeasurableEmbedding φ :=
    φ.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have : (μ.map φ).IsAddHaarMeasure := φ.toContinuousLinearEquiv.isAddHaarMeasure_map μ
  -- The image of `μ` is a multiple `c • volume`, and `c` is the measure of the fundamental domain,
  -- whose image is the unit cube.
  obtain ⟨c, hc⟩ : ∃ c : ENNReal, μ.map φ = c • volume :=
    ⟨_, by rw [← addHaarMeasure_eq_volume_pi ι]; exact Measure.addHaarMeasure_unique _ _⟩
  have hμ (t : Set E) : μ t = c * volume (φ '' t) := by
    rw [← smul_eq_mul, ← Measure.smul_apply, ← hc, hφ.map_apply,
      Set.preimage_image_eq t φ.injective]
  have hy (y : ι → ℝ) (i : ι) : b.repr (φ.symm y) i = y i := by
    rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]
  have hF : φ '' ZSpan.fundamentalDomain b = Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1 := by
    ext y
    simp only [LinearEquiv.image_eq_preimage_symm, Set.mem_preimage, ZSpan.mem_fundamentalDomain,
      hy]
    simp
  rw [hμ s, hμ, hF, Real.volume_pi_Ico]
  simp

end TauCeti

universe u

namespace ZLattice

/-- A vector lies in the pull-back of a lattice along a linear map exactly when its image lies in
the lattice. -/
@[simp]
theorem mem_comap (K : Type*) [NormedField K] {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (L : Submodule ℤ E)
    (e : F →ₗ[K] E) {x : F} : x ∈ ZLattice.comap K L e ↔ e x ∈ L :=
  Iff.rfl

/-- The restriction `L ∩ V` of a discrete subgroup `L` to a subspace `V`, viewed as a subgroup of
`V`, is discrete. -/
instance instDiscreteTopologyComapSubtype {K : Type*} [NormedField K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace K E] (L : Submodule ℤ E) [DiscreteTopology L]
    (V : Submodule K E) : DiscreteTopology (ZLattice.comap K L V.subtype) :=
  comap_discreteTopology K L continuous_subtype_val V.injective_subtype

/-- A discrete subgroup `L` is a full lattice in its `K`-span: viewed as a subgroup of
`span K L`, it spans that space. -/
instance instIsZLatticeComapSpanSubtype {K : Type*} [NormedField K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace K E] (L : Submodule ℤ E) [DiscreteTopology L] :
    IsZLattice K (ZLattice.comap K L (Submodule.span K (L : Set E)).subtype) :=
  ⟨by rw [ZLattice.coe_comap]; exact Submodule.span_span_coe_preimage⟩

section LinearIsometryEquiv

variable {K : Type*} [NormedField K] {E F : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [NormedAddCommGroup F] [NormedSpace K F] (L : Submodule ℤ E) [DiscreteTopology L]
  (e : F ≃ₗᵢ[K] E)

-- Mathlib states these instances for the map underlying a continuous linear equivalence; the
-- map underlying a linear isometry equivalence is the same by definition, but instance search
-- does not see through `LinearIsometryEquiv.toContinuousLinearEquiv`.

end LinearIsometryEquiv

/-- A finitely generated full lattice in a normed space over a normed field `K` forces the space
to be finite-dimensional over `K`: finitely many generators span it. -/
theorem finiteDimensional_of_isZLattice {K : Type*} [NormedField K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace K E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice K L] [Module.Finite ℤ L] : FiniteDimensional K E :=
  Module.finite_def.2 <| by
    simpa [IsZLattice.span_top] using (Module.Finite.iff_fg.1 ‹Module.Finite ℤ L›).span (A := K)

/-- A lattice whose squared norms are all multiples `c m` (`m : ℤ`) of a constant `c > 0` is
discrete: a nonzero vector has squared norm at least `c`, hence norm at least `√c`. -/
theorem discreteTopology_of_norm_sq_mem_int_mul {E : Type*} [NormedAddCommGroup E]
    {L : Submodule ℤ E} {c : ℝ} (hc : 0 < c) (h : ∀ x ∈ L, ∃ m : ℤ, ‖x‖ ^ 2 = c * m) :
    DiscreteTopology L := by
  refine DiscreteTopology.of_forall_le_norm (Real.sqrt_pos.2 hc) fun y hy ↦ ?_
  obtain ⟨m, hm⟩ := h y y.property
  have hy0 : 0 < ‖(y : E)‖ := norm_pos_iff.2 fun h0 ↦ hy (Subtype.ext h0)
  have hm1 : (1 : ℝ) ≤ m := by
    have hmpos : (0 : ℝ) < m := by
      by_contra hneg
      nlinarith [pow_pos hy0 2]
    exact_mod_cast (Int.cast_pos.1 hmpos : 0 < m)
  have h1 : c ≤ ‖(y : E)‖ ^ 2 := by nlinarith
  exact (Real.sqrt_le_iff.2 ⟨hy0.le, h1⟩).trans_eq (Submodule.norm_coe y).symm

variable (K : Type*) [NormedField K] [LinearOrder K] [IsStrictOrderedRing K] [HasSolidNorm K]
  [FloorRing K] {E : Type u} [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
  [ProperSpace E]

/-- A full lattice is the `ℤ`-span of a `K`-basis of the ambient space, indexed by a finite
type. -/
theorem exists_basis_span_eq (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice K L] :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (b : Basis ι K E),
      Submodule.span ℤ (Set.range b) = L :=
  have := module_finite K L
  have := module_free K L
  ⟨_, inferInstance, Classical.decEq _, (Free.chooseBasis ℤ L).ofZLatticeBasis K L,
    (Free.chooseBasis ℤ L).ofZLatticeBasis_span K L⟩

end ZLattice

namespace AddMonoidHom

end AddMonoidHom

section

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

end

-- port: at d13f23b7 `IsZLattice ℝ L.toIntSubmodule` asks for this instance, which 31ce06ea finds
instance TauCeti.discreteTopology_toIntSubmodule_port {E : Type*} [TopologicalSpace E]
    [AddCommGroup E] (L : AddSubgroup E) [DiscreteTopology L] :
    DiscreteTopology L.toIntSubmodule :=
  ‹DiscreteTopology L›
