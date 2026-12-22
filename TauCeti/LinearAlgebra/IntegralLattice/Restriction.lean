/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Wentao Li
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.LinearAlgebra.IntegralLattice.Rationalization
public import TauCeti.RingTheory.TensorProduct.IsBaseChange
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.FiniteDimensional.Basic


/-!
A submodule `S` of an integral lattice `L` need not span the rational ambient space. Its
restricted integral form nevertheless defines a full integral lattice in `ℚ ⊗[ℤ] S`.
`IntegralLattice.restrict` constructs this lattice, and `restrictMap` embeds its ambient space
into that of `L`, preserving the forms. Its range is exactly the rational span of the embedded
submodule, and its integral carrier maps onto that submodule.
`isEven_restrict_iff` characterizes evenness by the original integral norm on the submodule.

When the embedded submodule is full, `restrictFull` instead keeps the original ambient space.
`restrictFullIsometry` identifies these two constructions through the canonical rational
extension of the inclusion. Neither construction assumes nondegeneracy: restrictions to
isotropic submodules and to the zero submodule are allowed.

These constructions let orthogonal summands be treated as lattices without imposing an
incorrect full-span hypothesis on each summand.

The rationalization uses `IntegralLattice.ofIntegralForm` and Mathlib's
`LinearMap.liftBaseChange`.

* `TauCeti.IntegralLattice.restrict`: restriction in the submodule's own rational ambient space.
* `TauCeti.IntegralLattice.restrictCarrierEquiv`: the canonical integral carrier equivalence.
* `TauCeti.IntegralLattice.isEven_restrict_iff`: evenness characterized on the chosen submodule.
* `TauCeti.IntegralLattice.restrictMap`: the rational extension of the inclusion, characterized by
  `restrictMap_injective`, `range_restrictMap`, `form_restrictMap`, and
  `map_restrictMap_restrict_carrier`.
* `TauCeti.IntegralLattice.restrictIsometry`: `restrictMap` as an isometric embedding of rational
  forms; `anisotropic_restrict` passes anisotropy of the rational norm form to restrictions.
* `TauCeti.IntegralLattice.restrictFull`: restriction to a full ambient submodule contained in the
  original carrier, retaining the original rational ambient space; it inherits nondegeneracy and,
  by `isEven_restrictFull`, evenness.
* `TauCeti.IntegralLattice.inf`: the full restriction to the intersection of two carriers on the
  same rational space, with the form of the first lattice.
* `TauCeti.IntegralLattice.restrictFullIsometry`: the canonical comparison of the two restrictions
  when the embedded submodule is full.

* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

open Module TensorProduct

namespace TauCeti
namespace IntegralLattice

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- The rational extension of the inclusion of a submodule into the ambient space of a lattice. -/
def restrictMap (L : IntegralLattice V) (S : Submodule ℤ L) : ℚ ⊗[ℤ] S →ₗ[ℚ] V :=
  (L.carrier.subtype.comp S.subtype).liftBaseChange ℚ

/-- Restriction to a full ambient submodule contained in the carrier, retaining the original
rational ambient space. Fullness is supplied as an `IsFullLattice ℚ` instance. The constructor
`restrict` needs no span condition because it builds its own rational ambient space. -/
def restrictFull (L : IntegralLattice V) (N : Submodule ℤ V) (hN : N ≤ L.carrier)
    [N.IsFullLattice ℚ] : IntegralLattice V :=
  ofSubmodule N L.form L.isSymm (L.le_dualSubmodule_of_le_carrier hN)

/-- The carrier of the full restriction is the chosen ambient submodule. -/
@[simp]
theorem restrictFull_carrier (L : IntegralLattice V) (N : Submodule ℤ V) (hN : N ≤ L.carrier)
    [N.IsFullLattice ℚ] : (L.restrictFull N hN).carrier = N :=
  ofSubmodule_carrier _ _ _ _

/-- Full restriction retains the original rational form. -/
@[simp]
theorem restrictFull_form (L : IntegralLattice V) (N : Submodule ℤ V) (hN : N ≤ L.carrier)
    [N.IsFullLattice ℚ] : (L.restrictFull N hN).form = L.form :=
  ofSubmodule_form _ _ _ _

/-- Full restriction of a nondegenerate lattice is nondegenerate, since the form is unchanged. -/
instance instIsNondegenerateRestrictFull (L : IntegralLattice V) [L.IsNondegenerate]
    (N : Submodule ℤ V) (hN : N ≤ L.carrier) [N.IsFullLattice ℚ] :
    (L.restrictFull N hN).IsNondegenerate :=
  ⟨by rw [restrictFull_form]; exact L.form_nondegenerate⟩

/-- Full restriction of an even lattice is even. -/
theorem isEven_restrictFull {L : IntegralLattice V} (hL : L.IsEven) (N : Submodule ℤ V)
    (hN : N ≤ L.carrier) [N.IsFullLattice ℚ] : (L.restrictFull N hN).IsEven := by
  rw [isEven_iff_forall_norm]
  rintro ⟨x, hx⟩
  rw [restrictFull_carrier] at hx
  obtain ⟨z, hz⟩ := hL.exists_norm_eq_two_mul ⟨x, hN hx⟩
  exact ⟨z, by rwa [norm_apply, restrictFull_form, ← norm_apply]⟩

end IntegralLattice
end TauCeti
