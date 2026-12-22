/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Algebra.GroupAction.AlgHom
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.OpenSubgroup
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
`Mathlib/FieldTheory/KrullTopology.lean` supplies the Krull topology on `Gal(L/K)`. For an element
`x` integral over `K`, the orbit map `σ ↦ σ x` is locally constant. Consequently, a unit whose
underlying element is integral over `K` has an open stabilizer. Both results apply to arbitrary
field extensions `L/K`, including transcendental extensions. An isomorphism of extensions
`L ≃ₐ[K] L'` conjugates `Gal(L/K)` onto `Gal(L'/K)` continuously, so Galois groups of isomorphic
extensions are isomorphic as topological groups.

Through Mathlib's `continuousSMul_iff_stabilizer_isOpen` this is what makes the units of an
algebraic extension a *discrete module* over the Galois group, in the sense continuous cohomology
asks for; `TauCeti.unitsCoeff_continuousSMul` is that consequence for a separable closure. The
additive counterpart is `TauCeti.continuousSMul_forcedDiscrete`: an algebraic extension `L`, with
the discrete topology imposed by `TauCeti.ForcedDiscrete`, is a discrete `Gal(L/K)`-module.

* `IsIntegral.isLocallyConstant_apply`: for `x` integral over `K`, the orbit map
  `σ ↦ σ x` on `Gal(L/K)` is locally constant.
* `Matrix.isLocallyConstant_map`: the orbit map of a finite matrix with integral entries is
  locally constant.
* `IsLocallyConstant.of_mul_eq_of_fixes`: a function on `Gal(L/K)` invariant under right
  multiplication by the automorphisms fixing a finite set of integral elements is locally constant.
* `Units.stabilizer_isOpen_of_isIntegral`: the stabilizer of a unit of `L` whose underlying
  element is integral over `K` is open in `Gal(L/K)`.
* `AlgHom.stabilizer_isOpen`: the stabilizer of a point `A →ₐ[K] L` of a finite-dimensional
  `K`-algebra, under the postcomposition action of `Gal(L/K)`, is open.
* `AlgEquiv.autCongr_mem_fixingSubgroup_iff`: conjugation by `e : L ≃ₐ[K] L'` carries the
  subgroup fixing `e⁻¹(E)` onto the subgroup fixing `E`.
* `AlgEquiv.continuous_autCongr`: an isomorphism of field extensions `L ≃ₐ[K] L'` induces a
  continuous isomorphism `Gal(L/K) ≃* Gal(L'/K)` by conjugation.
* `AlgEquiv.autCongrContinuousMulEquiv`: that conjugation, as an isomorphism of topological
  groups `Gal(L/K) ≃ₜ* Gal(L'/K)`.
* `IntermediateField.isOpen_ker_comp_restrictNormalHom`: an additive homomorphism from
  `Gal(E/K)` for a finite normal intermediate field `E`, read on `Gal(L/K)` through restriction,
  has open kernel.
* `TauCeti.continuousSMul_forcedDiscrete`: for an algebraic extension `L/K`, `ForcedDiscrete L` is
  a discrete `Gal(L/K)`-module.
-/

public section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

open scoped IntermediateField Pointwise Topology in
/-- The orbit map of an integral element is locally constant for the Krull topology.
The extension `L/K` may be transcendental. -/
theorem IsIntegral.isLocallyConstant_apply {x : L} (hx : IsIntegral K x) :
    IsLocallyConstant fun σ : Gal(L/K) ↦ σ x := by
  have : FiniteDimensional K K⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ₀ ↦ ?_
  have hmem : σ₀ ∈ σ₀ • (K⟮x⟯.fixingSubgroup : Set Gal(L/K)) := ⟨1, one_mem _, mul_one σ₀⟩
  filter_upwards [(K⟮x⟯.fixingSubgroup_isOpen.leftCoset σ₀).mem_nhds hmem]
  rintro _ ⟨τ, hτ, rfl⟩
  simp only [smul_eq_mul, AlgEquiv.mul_apply]
  rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ x
    (IntermediateField.mem_adjoin_simple_self K x)]

/-- The stabilizer of a unit whose underlying element is integral over `K` is open for the
Krull topology. The extension `L/K` may be transcendental. -/
theorem Units.stabilizer_isOpen_of_isIntegral (u : Lˣ) (hu : IsIntegral K (u : L)) :
    IsOpen (MulAction.stabilizer Gal(L/K) u : Set Gal(L/K)) := by
  convert hu.isLocallyConstant_apply.isOpen_fiber (u : L) using 1
  ext σ
  simp [MulAction.mem_stabilizer_iff, Units.ext_iff]

namespace TauCeti

end TauCeti
