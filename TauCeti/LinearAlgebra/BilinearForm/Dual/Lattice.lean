/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.LocalizedModule.Submodule
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
This file develops the duality theory for full lattices in vector spaces equipped with a
nondegenerate bilinear form over a fraction field.

* `LinearMap.BilinForm.dualSubmoduleToDual_surjective`: surjectivity of
  `dualSubmoduleToDual` for a full lattice and nondegenerate bilinear form.
* `LinearMap.BilinForm.dualSubmoduleEquivDual`: the canonical linear equivalence
  `B.dualSubmodule N ≃ₗ[R] Module.Dual R N`.
* `LinearMap.BilinForm.dualSubmoduleEquivDual_apply`: evaluation of
  `dualSubmoduleEquivDual` is `B.dualSubmoduleToDual N`.
* `LinearMap.BilinForm.dualSubmodule_dualSubmodule_flip`: double duality for free
  full lattices using `B.flip`.
* `LinearMap.BilinForm.dualSubmodule_flip_dualSubmodule`: double duality for free
  full lattices with `B.flip` on the outside.
* `LinearMap.BilinForm.isFullLattice_dualSubmodule`: the dual of a free full lattice is a full
  lattice.
* `LinearMap.BilinForm.fg_of_le_dualSubmodule`: over a Noetherian ring, a submodule which spans
  the ambient finite-dimensional space and lies in its own dual is finitely generated.

* `LinearMap.BilinForm.dualSubmodule_anti`: dualizing reverses inclusions.
* `LinearMap.BilinForm.det_toMatrix_smul_mem_span`: Cramer's rule for dual lattices; if the Gram
  matrix of a basis `b` has entries in `R`, then its determinant times any element of the dual of
  `span R b` lies in `span R b`.
-/

public section

open Module Matrix

namespace LinearMap.BilinForm

universe u

section Cramer

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

end Cramer

variable {R K V : Type*} [CommRing R] [IsDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K] [Module.IsTorsionFree R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- For a nondegenerate bilinear form `B` over the fraction field and a full lattice `N`, Mathlib's
canonical pairing `B.dualSubmoduleToDual N` from the dual lattice to the dual of `N` is
surjective. No lattice basis is needed. -/
theorem dualSubmoduleToDual_surjective
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (N : Submodule R V) [N.IsFullLattice K] :
    Function.Surjective (B.dualSubmoduleToDual N) := by
  -- A linear form on the lattice extends to the fraction field, where nondegeneracy represents it
  -- by an ambient vector; that vector lies in the dual lattice and maps to the form.
  have := Module.Finite.of_isFullLattice (A := K) N
  have := N.isLocalizedModule_subtype_of_span_eq_top (nonZeroDivisors R)
    (Submodule.IsFullLattice.span_eq_top (A := K))
  intro f
  let fK : Module.Dual K V :=
    IsLocalizedModule.mapExtendScalars (nonZeroDivisors R) N.subtype (Algebra.linearMap R K) K f
  have hfK (n : N) : fK n = algebraMap R K (f n) :=
    IsLocalizedModule.map_apply (nonZeroDivisors R) N.subtype (Algebra.linearMap R K) f n
  let x := (B.toDual hB).symm fK
  have hx : x ∈ B.dualSubmodule N := by
    intro y hy
    rw [LinearMap.BilinForm.apply_toDual_symm_apply]
    exact Submodule.mem_one.mpr ⟨f ⟨y, hy⟩, (hfK ⟨y, hy⟩).symm⟩
  refine ⟨⟨x, hx⟩, ?_⟩
  ext n
  apply FaithfulSMul.algebraMap_injective R K
  rw [LinearMap.BilinForm.dualSubmoduleToDual_apply_apply,
    LinearMap.BilinForm.dualSubmoduleParing_spec]
  exact (B.apply_toDual_symm_apply fK n).trans (hfK n)

/-- The dual submodule of a full lattice is canonically isomorphic to its `R`-linear dual
whenever the ambient bilinear form is nondegenerate. -/
noncomputable def dualSubmoduleEquivDual
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (N : Submodule R V) [hN : N.IsFullLattice K] :
    B.dualSubmodule N ≃ₗ[R] Module.Dual R N :=
  LinearEquiv.ofBijective (B.dualSubmoduleToDual N)
    ⟨B.dualSubmoduleToDual_injective hB N hN.span_eq_top,
      LinearMap.BilinForm.dualSubmoduleToDual_surjective B hB N⟩

/-- The underlying linear map of `dualSubmoduleEquivDual` is `B.dualSubmoduleToDual N`. -/
@[simp]
theorem dualSubmoduleEquivDual_apply
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (N : Submodule R V) [N.IsFullLattice K] (x : B.dualSubmodule N) :
    LinearMap.BilinForm.dualSubmoduleEquivDual B hB N x = B.dualSubmoduleToDual N x :=
  LinearEquiv.ofBijective_apply (B.dualSubmoduleToDual N) x

omit [IsDomain R] [Module.IsTorsionFree R K] [IsFractionRing R K] in
/-- Dualizing by `B.flip` and then by `B` recovers the original free full lattice. -/
theorem dualSubmodule_dualSubmodule_flip
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (N : Submodule R V) [N.IsFullLattice K] [Module.Free R N] :
    B.dualSubmodule (B.flip.dualSubmodule N) = N := by
  have := Submodule.IsLattice'.finite K N
  let b := Module.Free.chooseBasis R N
  let b_ext := b.extendOfIsFullLattice K
  calc
    B.dualSubmodule (B.flip.dualSubmodule N) =
        B.dualSubmodule (B.flip.dualSubmodule (Submodule.span R (Set.range b_ext))) :=
      congrArg (fun S => B.dualSubmodule (B.flip.dualSubmodule S))
        (b.span_range_extendOfIsFullLattice (K := K)).symm
    _ = Submodule.span R (Set.range b_ext) :=
      B.dualSubmodule_dualSubmodule_flip_of_basis hB b_ext
    _ = N := b.span_range_extendOfIsFullLattice (K := K)

omit [IsDomain R] [Module.IsTorsionFree R K] [IsFractionRing R K] in
/-- Dualizing by `B` and then by `B.flip` recovers the original free full lattice. -/
theorem dualSubmodule_flip_dualSubmodule
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (N : Submodule R V) [N.IsFullLattice K] [Module.Free R N] :
    B.flip.dualSubmodule (B.dualSubmodule N) = N := by
  have h := LinearMap.BilinForm.dualSubmodule_dualSubmodule_flip B.flip hB.flip N
  have hflip : B.flip.flip = B := by ext; rfl
  rwa [hflip] at h

omit [IsDomain R] [Module.IsTorsionFree R K] in
/-- The dual submodule of a free full lattice for a nondegenerate bilinear form is a full lattice:
it is the span of the dual basis of a lattice basis. -/
theorem isFullLattice_dualSubmodule
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (N : Submodule R V) [N.IsFullLattice K] [Module.Free R N] :
    (B.dualSubmodule N).IsFullLattice K := by
  classical
  have := Submodule.IsLattice'.finite K N
  let b := (Module.Free.chooseBasis R N).extendOfIsFullLattice K
  rw [← (Module.Free.chooseBasis R N).span_range_extendOfIsFullLattice (K := K),
    B.dualSubmodule_span_of_basis hB b]
  exact Submodule.isFullLattice_span (Set.finite_range _) (B.dualBasis hB b).span_eq

section FG

variable {A K M : Type*} [CommRing A] [Field K] [AddCommGroup M] [Algebra A K] [Module A M]
  [Module K M] [IsScalarTower A K M] [FiniteDimensional K M]

end FG

end LinearMap.BilinForm
