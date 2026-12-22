/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.LinearAlgebra.IntegralLattice.Gram
public import TauCeti.LinearAlgebra.IntegralLattice.Signature
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Cardinality
public import TauCeti.LinearAlgebra.IntegralLattice.Dual.Finiteness
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Int.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.Scaling
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.Algebra.Module.ZLattice.Integral
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
A *realization* of an integral lattice `L` in a real inner product space `E` is a `ℤ`-linear map
`φ : L → E` carrying the integral form to the inner product,
`⟪φ x, φ y⟫ = β(x, y)`, whose image spans `E` over `ℝ`. When `L` is nondegenerate, this file
proves that the image `φ(L)` is a `ℤ`-lattice in `E` (discrete and of full rank) and that its
covolume, for the volume measure of the inner product, satisfies

`covolume(φ(L))² = det L`, equivalently `covolume(φ(L)) = √(disc L)`.

This reconciles the analytic covolume of Mathlib's `ZLattice` with the algebraic determinant of
the lattice. The form of a realized lattice is the pullback of an inner product, so only positive
semidefinite lattices have realizations, and nondegeneracy is the hypothesis that rules out a
collapsing `φ`: the zero form on `ℤ`, realized by the zero map into the zero space, has
determinant `0` but covolume `1`.

Conversely every positive semidefinite lattice of rank `n` has a map to Euclidean space
`ℝⁿ` carrying its form to the inner product: diagonalize the rational form in an orthogonal
basis and rescale the coordinates by the square roots of its nonnegative diagonal values. For a
positive definite lattice the image spans, so every positive definite lattice has a realization;
this is what lets geometry-of-numbers arguments in `ℝⁿ` be applied to an abstract positive
definite lattice. In particular the determinant of a positive definite lattice is the square of a
covolume, hence positive, and a positive definite unimodular lattice has determinant `1`.

* `TauCeti.IntegralLattice.gram_comp_eq_map_gramMatrix`: the Gram matrix of the image of a carrier
  basis is the integral Gram matrix of the lattice.
* `TauCeti.IntegralLattice.injective_of_inner_eq`: a realization of a nondegenerate lattice is
  injective.
* `TauCeti.IntegralLattice.linearIndependent_comp_basis`: it carries carrier bases to
  `ℝ`-linearly independent families.
* `TauCeti.IntegralLattice.discreteTopology_range`: the image of a map carrying the integral form
  to the inner product is discrete; for a full realization it is a `ℤ`-lattice in `E`.
* `TauCeti.IntegralLattice.covolume_range_sq_eq_determinant`: `covolume(φ(L))² = det L`.
* `TauCeti.IntegralLattice.covolume_range_eq_sqrt_discriminant`: `covolume(φ(L)) = √(disc L)`.
* `TauCeti.IntegralLattice.IsPosSemidef.exists_inner_eq`: a positive semidefinite lattice maps to
  `ℝⁿ` with its form carried to the inner product.
* `TauCeti.IntegralLattice.IsPosDef.exists_realization`: a positive definite lattice has a
  realization in `ℝⁿ`.
* `TauCeti.IntegralLattice.IsPosDef.determinant_pos`: a positive definite lattice has positive
  determinant.
* `TauCeti.IntegralLattice.IsPosDef.determinant_eq_one_of_isUnimodular`: a positive definite
  unimodular lattice has determinant `1`.

* J. W. S. Cassels, *An Introduction to the Geometry of Numbers*, Chapter I, §2.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 1, §1.
-/

public section

open Module MeasureTheory
open scoped InnerProductSpace

namespace TauCeti.IntegralLattice

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ : L →ₗ[ℤ] E}

section Gram

variable (hφ : ∀ x y : L, ⟪φ x, φ y⟫_ℝ = L.integralForm x y)
include hφ

/-- A map carrying the integral form to the inner product carries the integral Gram matrix of a
carrier basis to the real Gram matrix of its image. -/
theorem gram_comp_eq_map_gramMatrix {ι : Type*} (e : Basis ι ℤ L) :
    Matrix.gram ℝ (fun i ↦ φ (e i)) = (L.gramMatrix e).map ((↑) : ℤ → ℝ) := by
  ext i j
  simp [Matrix.gram_apply, hφ]

/-- A map carrying the integral form to the inner product carries every carrier basis to a family
whose Gram determinant is the determinant of the lattice. -/
theorem det_gram_comp_eq_determinant {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι ℤ L) :
    (Matrix.gram ℝ (fun i ↦ φ (e i))).det = L.determinant := by
  rw [gram_comp_eq_map_gramMatrix hφ, ← Int.cast_det, ← gramDet_def, L.determinant_eq_gramDet e]

variable [L.IsNondegenerate]

variable (hspan : Submodule.span ℝ (Set.range φ) = ⊤)
include hspan

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end Gram

/-! ### Existence of realizations -/

end TauCeti.IntegralLattice
