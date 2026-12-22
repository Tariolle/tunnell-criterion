/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Backport.Mathlib.Algebra.Module.Lattice.Basic
public import Backport.Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import Mathlib.Algebra.Module.LocalizedModule.Int
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.Submodule
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Group.Submonoid.Units
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Span
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic


/-!
This file provides generic results about full submodules over commutative algebras. It relates
bases and ranks of full submodules to their ambient spaces. It also extends integral linear
equivalences between full submodules to linear equivalences of their ambient modules, and proves
that surjective linear maps preserve full lattices over fraction fields, as do finite
products and translation by a group acting linearly over both scalar rings. Injective linear
maps pull back full lattices over localizations of Noetherian commutative rings. Scalar extension
of a free full lattice recovers its ambient module. Over a discrete valuation ring with maximal
ideal `𝔪`, the maximal ideal and every nonzero scalar of the fraction field translate submodules as
powers of a uniformizer do, so no homothety moves a submodule between `𝔪 N` and `N` to another
one strictly between them. Finally, the stabilizer of a free full lattice `L` in the ambient
automorphism group is the automorphism group of `L`, hence `GL_n` of the coefficients in a basis
of `L`.

* `Module.Basis.span_range_extendOfIsFullLattice`: the span of an extended lattice basis is the
  lattice.
* `Module.Basis.extendOfIsFullLattice_repr_coe`: the ambient coordinates of a lattice vector are
  the images of its lattice coordinates.
* `Module.Basis.toAddSubgroup_eq_closure_range_extendOfIsFullLattice`: the additive
  closure of an extended lattice basis is the lattice's underlying additive subgroup.
* `Submodule.IsFullLattice.relIndex_ne_zero`: a full `ℤ`-lattice has finite index in every
  full `ℤ`-lattice.
* `Submodule.IsFullLattice.relIndex_span_eq_abs_det_mul`: the indices of a full `ℤ`-lattice
  in the `ℤ`-spans of two `ℚ`-bases differ by the determinant of the change of basis.
* `Submodule.toAddSubgroup_submoduleOf`: taking the underlying additive subgroup commutes
  with restricting a submodule to another submodule.
* `Submodule.natCard_quotient_submoduleOf`: the order of `N / (L ∩ N)` is `[N : L]`.
* `Submodule.natCard_quotient_comap_eq_index_range_restrict`: for `g` with `g L ⊆ L`,
  `ker g ⊆ L` and `L ⊆ range g`, `Nat.card (g⁻¹ L / L)` is the index of `g L` in `L` (both `0` if
  infinite); `Submodule.natCard_quotient_comap_eq_index_range_restrict_of_bijective` is the case
  of a bijective `g`.
* `Submodule.isFullLattice_span`: the span of a finite set spanning the ambient module is a full
  lattice; `Module.Basis.isFullLattice_span_range` specializes this to the span of a finite basis.
* `Submodule.isFullLattice_comap_of_isLocalization`: pullback of a full lattice along an injective
  linear map over a localization of a Noetherian commutative ring.
* `Submodule.isFullLattice_comap`: the specialization to the total ring of fractions.
* `Module.Finite.of_isFullLattice`: a module containing a full lattice is finite.
* `Submodule.finrank_eq_finrank`: a full lattice and its ambient space have the
  same finrank.
* `Submodule.IsLattice'.pointwise_smul`, `Submodule.IsFullLattice.pointwise_smul`: a group acting by
  maps linear over both scalar rings moves (full) lattices to (full) lattices.
* `Submodule.IsFullLattice.pi`: the product of a finite family of full lattices is a full lattice.
* `Submodule.IsFullLattice.prod`: the product of two full lattices is a full lattice.
* `Submodule.IsFullLattice.map`: a linear equivalence sends a full lattice to a full lattice.
* `LinearEquiv.extendOfIsFullLattice`: extension of an `R`-linear equivalence between
  full submodules to their ambient `K`-modules.
* `Submodule.isBaseChange_subtype`: the inclusion of a free full lattice
  submodule into its ambient module is a base change.
* `LinearMap.det_eq_algebraMap_det_of_isFullLattice`: an endomorphism of the ambient space which
  restricts to an endomorphism of a free full lattice has the determinant of that restriction.
* `Submodule.rationalizationEquiv`: the canonical equivalence from the scalar extension
  of a free full lattice submodule to its ambient module.
* `Submodule.IsLattice'.exists_ne_zero_smul_mem`: some nonzero multiple of every ambient vector
  lies in a submodule spanning the ambient space over the fraction field, such as a full lattice.
* `Submodule.exists_ne_zero_smul_mem_baseChange`: the same holds for every element of a scalar
  extension and the base change of such a submodule.
* `Submodule.IsLattice'.exists_ne_zero_forall_smul_mem`: a single nonzero scalar multiplies a
  finitely generated submodule into a submodule spanning the ambient space over `K`.
* `Submodule.IsFullLattice.exists_maximalIdeal_pow_smul_le`: over a discrete valuation ring, a power
  of the maximal ideal multiplies a finitely generated submodule into a full lattice.
* `Submodule.maximalIdeal_smul_eq_units_smul`: over a discrete valuation ring, the maximal ideal
  multiplies submodules as a uniformizer does.
* `Submodule.exists_units_maximalIdeal_smul_eq`: over a discrete valuation ring, some uniformizer,
  viewed as a nonzero scalar of the fraction field, multiplies every submodule as `𝔪` does.
* `Submodule.exists_smul_eq_zpow_smul`: over a discrete valuation ring, every nonzero scalar of
  the fraction field translates submodules as a power of a uniformizer does.
* `Submodule.smul_eq_self_of_maximalIdeal_smul_lt`: a homothety placing a submodule `M` between
  `𝔪 N` and `N` strictly between them fixes `M`.
* `Submodule.IsFullLattice.of_maximalIdeal_smul_le`: over a discrete valuation ring, a submodule
  between `𝔪 L` and a full lattice `L` is a full lattice.
* `Submodule.stabilizerMulEquiv`: the stabilizer of a free full lattice `L` in `V ≃ₗ[K] V` is
  isomorphic to `L ≃ₗ[R] L` by restriction.
* `Module.Basis.stabilizerMulEquivGL`: in an `R`-basis of `L`, that stabilizer is `GL ι R`, and
  `Module.Basis.map_stabilizerMulEquivGL_apply` reads its matrices in the extended `K`-basis.
* `Module.Basis.mem_stabilizer_iff_exists_map_eq_toMatrix`: an ambient automorphism stabilizes
  `L` exactly when its matrix in the extended basis comes from `GL ι R`.
* `TensorProduct.rationalizationEquiv_baseChange_unitTmulEquiv`: rationalizing that
  unit-tensor lattice returns the scalar extension one started from.

* See N. Bourbaki, *Commutative Algebra*, Chapter VII, §4 for lattice theory over Dedekind domains.
-/

public section

open Module TensorProduct

namespace TauCeti

universe u v w

section

variable {R K V : Type*} [CommRing R] [CommRing K] [Algebra R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- The `R`-span of the ambient `K`-basis obtained from an `R`-basis of a lattice is the lattice
itself. -/
theorem _root_.Module.Basis.span_range_extendOfIsFullLattice {κ : Type*} {N : Submodule R V}
    [N.IsFullLattice K] (b : Basis κ R N) :
    Submodule.span R (Set.range (b.extendOfIsFullLattice K)) = N := by
  have hrange : Set.range (b.extendOfIsFullLattice K) = Set.range (N.subtype ∘ b) :=
    congrArg Set.range (funext fun i ↦ Basis.extendOfIsFullLattice_apply K b i)
  rw [hrange, Set.range_comp, ← Submodule.map_span, b.span_eq,
    Submodule.map_top, Submodule.range_subtype]

end

section

variable {R A V : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]

/-- A module containing a full lattice is finite: the generators of the lattice span it. -/
theorem _root_.Module.Finite.of_isFullLattice (M : Submodule R V) [M.IsFullLattice A] :
    Module.Finite A V := by
  obtain ⟨s, hs⟩ := Submodule.IsLattice'.fg (A := A) (M := M)
  exact ⟨⟨s, by rw [← Submodule.span_span_of_tower R, hs, Submodule.IsFullLattice.span_eq_top]⟩⟩

end

section

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

end

section

variable {R : Type*} {K : Type*} {V : Type u} {W : Type v}
variable [CommRing R] [CommRing K] [Algebra R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
variable [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]

/-- Extend an `R`-linear equivalence between full submodules uniquely to their ambient
`K`-modules. -/
noncomputable def _root_.LinearEquiv.extendOfIsFullLattice {S : Submodule R V} {T : Submodule R W}
    [S.IsFullLattice K] [T.IsFullLattice K] [Module.Free R S] (e : S ≃ₗ[R] T) : V ≃ₗ[K] W :=
  let b := Module.Free.chooseBasis R S
  (b.extendOfIsFullLattice K).equiv ((b.map e).extendOfIsFullLattice K) (Equiv.refl _)

/-- The ambient extension of a full-submodule equivalence agrees with it on the submodule. -/
@[simp]
theorem _root_.LinearEquiv.extendOfIsFullLattice_apply {S : Submodule R V} {T : Submodule R W}
    [S.IsFullLattice K] [T.IsFullLattice K] [Module.Free R S] (e : S ≃ₗ[R] T) (x : S) :
    LinearEquiv.extendOfIsFullLattice (K := K) e (x : V) = (e x : W) := by
  let b := Module.Free.chooseBasis R S
  have h :
      (LinearEquiv.extendOfIsFullLattice (K := K) e).toLinearMap.restrictScalars R ∘ₗ S.subtype =
        T.subtype ∘ₗ e.toLinearMap := by
    apply b.ext
    intro i
    dsimp only [b]
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.subtype_apply,
      LinearEquiv.coe_toLinearMap]
    rw [← Basis.extendOfIsFullLattice_apply K (Module.Free.chooseBasis R S) i]
    -- Expose the constructed basis equivalence so `Basis.equiv_apply` can identify its values.
    unfold LinearEquiv.extendOfIsFullLattice
    rw [Basis.equiv_apply, Basis.extendOfIsFullLattice_apply, Basis.map_apply, Equiv.refl_apply]
  exact LinearMap.congr_fun h x

/-- The ambient extension maps the source full submodule onto the target full submodule. -/
theorem _root_.LinearEquiv.extendOfIsFullLattice_map {S : Submodule R V} {T : Submodule R W}
    [S.IsFullLattice K] [T.IsFullLattice K] [Module.Free R S] (e : S ≃ₗ[R] T) :
    S.map ((LinearEquiv.extendOfIsFullLattice (K := K) e).restrictScalars R).toLinearMap = T := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hmem : (e (⟨x, hx⟩ : S) : W) ∈ T := (e ⟨x, hx⟩).property
    rw [← LinearEquiv.extendOfIsFullLattice_apply (K := K)] at hmem
    simpa only [LinearEquiv.restrictScalars_apply, LinearEquiv.coe_toLinearMap] using hmem
  · intro y hy
    let yT : T := ⟨y, hy⟩
    let xS : S := e.symm yT
    refine ⟨(xS : V), xS.property, ?_⟩
    simpa only [LinearEquiv.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.extendOfIsFullLattice_apply] using congr_arg Subtype.val (e.apply_symm_apply yT)

end

end TauCeti

namespace Submodule

section Rationalization

variable {R : Type u} {K : Type v} {V' : Type w}
variable [CommRing R]
variable [CommRing K] [Algebra R K]
variable [AddCommGroup V'] [Module R V'] [Module K V'] [IsScalarTower R K V']



/-- The inclusion of a free full lattice submodule into its ambient module exhibits that module
as base change from `R` to `K`. -/
theorem isBaseChange_subtype (S : Submodule R V') [Module.Free R S] [S.IsFullLattice K] :
    IsBaseChange K S.subtype := by
  let b := Module.Free.chooseBasis R S
  let e : K ⊗[R] S ≃ₗ[K] V' :=
    (b.baseChange K).equiv (b.extendOfIsFullLattice K) (Equiv.refl _)
  have hmap : (e.toLinearMap.restrictScalars R).comp (TensorProduct.mk R K S 1) =
      S.subtype := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, TensorProduct.mk_apply,
      LinearEquiv.coe_coe, Submodule.subtype_apply]
    rw [← Module.Basis.baseChange_apply K b i, Basis.equiv_apply,
      Basis.extendOfIsFullLattice_apply, Equiv.refl_apply]
  exact IsBaseChange.of_equiv e fun x ↦ DFunLike.congr_fun hmap x

/-- The canonical equivalence from the scalar extension of a free full lattice submodule to its
ambient module. -/
noncomputable def rationalizationEquiv (S : Submodule R V') [Module.Free R S] [S.IsFullLattice K] :
    K ⊗[R] S ≃ₗ[K] V' :=
  (isBaseChange_subtype S).equiv

/-- The rationalization equivalence sends a pure tensor to scalar multiplication of the embedded
lattice vector. This equation characterizes the equivalence. -/
@[simp]
theorem rationalizationEquiv_tmul (S : Submodule R V') [Module.Free R S] [S.IsFullLattice K]
    (k : K) (x : S) : rationalizationEquiv S (k ⊗ₜ[R] x) = k • (x : V') :=
  (isBaseChange_subtype S).equiv_tmul k x

end Rationalization

section MapEquiv

variable {R A : Type*} {V : Type u} {W : Type v}
variable [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
variable [AddCommGroup W] [Module R W] [Module A W] [IsScalarTower R A W]

end MapEquiv

section Map

variable {R A : Type*} {V : Type u} {W : Type v}
variable [CommRing R] [Field A] [Algebra R A] [IsFractionRing R A]
variable [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
variable [AddCommGroup W] [Module R W] [Module A W] [IsScalarTower R A W]

end Map

section Pointwise

open scoped Pointwise

variable {R A V G : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
variable [Group G] [DistribMulAction G V] [SMulCommClass G R V] [SMulCommClass G A V]

end Pointwise

section Subsingleton

variable {R A V : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]

end Subsingleton

section Comap

variable {R A : Type*} {V : Type u} {W : Type v}
variable [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
variable [AddCommGroup W] [Module R W] [Module A W] [IsScalarTower R A W]

end Comap

section Pi

variable {R A : Type*} [CommRing R] [Field A] [Algebra R A] [IsFractionRing R A]
variable {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
  [∀ i, Module A (V i)] [∀ i, IsScalarTower R A (V i)]

end Pi

section Prod

variable {R A V W : Type*} [CommRing R] [Field A] [Algebra R A] [IsFractionRing R A]
  [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
  [AddCommGroup W] [Module R W] [Module A W] [IsScalarTower R A W]

/-- The product of two full lattices is a full lattice of the product. -/
instance IsFullLattice.prod (M : Submodule R V) (N : Submodule R W) [M.IsFullLattice A]
    [N.IsFullLattice A] : (M.prod N).IsFullLattice A where
  __ := IsLattice'.of_fg A ((IsLattice'.fg A M).prod (IsLattice'.fg A N))
  span_eq_top := by
    rw [Submodule.prod_coe, Submodule.span_prod_eq (R := A) M.zero_mem N.zero_mem,
      _root_.Submodule.IsFullLattice.span_eq_top, _root_.Submodule.IsFullLattice.span_eq_top,
      Submodule.prod_top]

end Prod

section Span

variable {R A V : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsFractionRing R A]
variable [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]

/-- The `R`-span of a finite set spanning `V` over `A` is a full lattice. In particular every
finite-dimensional vector space contains a lattice, the span of a basis. -/
theorem isFullLattice_span {s : Set V} (hs : s.Finite) (hspan : span A s = ⊤) :
    (span R s).IsFullLattice A where
  fg := ⟨hs.toFinset, by simp⟩
  linearIndepOn _ _ := (LinearIndependent.iff_fractionRing R A).mp
  span_eq_top := by rw [span_span_of_tower, hspan]

/-- The `R`-span of a finite `A`-basis `b` of `V` is a full `R`-lattice in `V` (over `A`). -/
instance _root_.Module.Basis.isFullLattice_span_range {ι : Type*} [Finite ι]
    (b : Module.Basis ι A V) :
    (span R (Set.range b)).IsFullLattice A :=
  isFullLattice_span (Set.finite_range b) b.span_eq

end Span

section Squeeze

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

end Squeeze

section Stabilizer

open scoped Pointwise

variable {R : Type*} (K : Type*) {V : Type*} [CommRing R] [CommRing K] [Algebra R K]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

section Free

variable (L : Submodule R V) [L.IsFullLattice K] [Module.Free R L]

end Free

variable {L : Submodule R V} [L.IsFullLattice K] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {K}

end Stabilizer

end Submodule

namespace TensorProduct

variable {R : Type u} {K : Type v} {M : Type w}

section CommRing

variable [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]

end CommRing

variable [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
variable [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

end TensorProduct

namespace Submodule.IsLattice'

universe u v w

variable {R : Type u} {K : Type v} {V' : Type w}
variable [CommRing R] [IsDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [AddCommGroup V'] [Module R V'] [Module K V'] [IsScalarTower R K V']

variable (K) in
omit [IsDomain R] in
/-- The `R`-finrank of a submodule spanning the ambient space over the fraction field `K`, in
particular of a full lattice, equals the `K`-finrank of the ambient space. -/
theorem _root_.Submodule.finrank_eq_finrank (N : Submodule R V')
    (hN : Submodule.span K (N : Set V') = ⊤) :
    Module.finrank R N = Module.finrank K V' := by
  have := IsDomain.of_faithfulSMul R K
  have := N.isLocalizedModule_subtype_of_span_eq_top (nonZeroDivisors R) hN
  rw [IsFractionRing.finrank_right_eq (R := R) (S := K) (N := V'),
    IsLocalizedModule.finrank_eq (nonZeroDivisors R) N.subtype le_rfl]

section Pointwise

open scoped Pointwise

variable [IsDiscreteValuationRing R]

end Pointwise

end Submodule.IsLattice'
