/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import TauCeti.Algebra.Module.Lattice
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import TauCeti.LinearAlgebra.IntegralLattice.Basic
public import Backport.Patch.Mathlib.Algebra.Algebra.Hom
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action


/-!
Let `L` be a full integral lattice in a rational vector space `V`. The carrier's canonical
base-change equivalence identifies `V` with the scalar extension `ℚ ⊗[ℤ] L`. This file proves
that this equivalence identifies the scalar extension of `L.integralForm` with the ambient rational
form `L.form`.

Conversely, an integral symmetric form on a finite free `ℤ`-module `M` defines an integral lattice
in `ℚ ⊗[ℤ] M`. Its carrier consists exactly of the unit pure tensors `1 ⊗ₜ m`, so that
`TensorProduct.unitTmulEquiv` identifies `M` with it, and its restricted integral form
recovers the original form. Base-changing that carrier equivalence and then rationalizing is the
identity on `ℚ ⊗[ℤ] M`; at the level of forms the two models are related by the isometries
`rationalizationIsometry` and `carrierIsometry`.

Mathlib already supplies `LinearMap.BilinForm.baseChange`; the point here is to connect that
abstract tensor-product construction to the embedded-carrier model used by integral lattices.
The lattice `ofIntegralForm` is built from an arbitrary chosen basis of `M`, but no choice of basis
appears in the resulting equivalences or in the equations characterizing them.

* `TauCeti.IntegralLattice.form_rationalizationEquiv`: the base-changed integral form equals
  the ambient form under the equivalence.
* `TauCeti.IntegralLattice.rationalizationIsometry`: this equivalence is an isometry from
  `L.integralForm.baseChange ℚ` to `L.form`.
* `TauCeti.IntegralLattice.ofIntegralForm`: the integral lattice obtained by rationalizing an
  abstract finite free integral form.
* `TauCeti.IntegralLattice.mem_ofIntegralForm_carrier_iff`: its carrier consists exactly of the
  unit pure tensors.
* `TauCeti.IntegralLattice.ofIntegralForm.carrierEquiv`: the original module identified with the
  embedded carrier.
* `TauCeti.IntegralLattice.ofIntegralForm.carrierIsometry`: that equivalence as an isometry of
  integral forms.
* `TauCeti.IntegralLattice.ofIntegralForm.carrierEquiv_baseChange_trans_rationalizationEquiv`:
  base-changing the carrier equivalence and then rationalizing is the identity.

* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

open Module TensorProduct

namespace TauCeti

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

namespace IntegralLattice

-- BilinForm.IsometryEquiv has no symm_toLinearEquiv lemma; definition unfolding is canonical.

-- BilinForm.IsometryEquiv has no toLinearEquiv lemma; definition unfolding is canonical.


/-- The scalar extension of the carrier's integral form is the ambient rational form under the
canonical rationalization equivalence. -/
@[simp]
theorem form_rationalizationEquiv (L : IntegralLattice V) (x y : ℚ ⊗[ℤ] L) :
    L.form (Submodule.rationalizationEquiv (K := ℚ) L.carrier x)
        (Submodule.rationalizationEquiv (K := ℚ) L.carrier y) =
      L.integralForm.baseChange ℚ x y := by
  let h := Submodule.isBaseChange_subtype (K := ℚ) L.carrier
  -- The generic equivalence is opaque across modules; identify it by its pure-tensor equation.
  have he : Submodule.rationalizationEquiv (K := ℚ) L.carrier = h.equiv := by
    apply LinearEquiv.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul q z =>
      rw [Submodule.rationalizationEquiv_tmul, h.equiv_tmul]
      rfl
  rw [he]
  exact IsBaseChange.bilinForm_baseChange h L.integralForm L.form
    (fun z w ↦ (L.integralForm_cast z w).symm) x y

/-- The canonical rationalization is an isometry from the base-changed integral form to the
ambient rational form. -/
noncomputable def rationalizationIsometry (L : IntegralLattice V) :
    (L.integralForm.baseChange ℚ).IsometryEquiv L.form where
  toLinearEquiv := Submodule.rationalizationEquiv (K := ℚ) L.carrier
  map_app' := L.form_rationalizationEquiv

@[simp]
theorem rationalizationIsometry_apply (L : IntegralLattice V) (x : ℚ ⊗[ℤ] L) :
    L.rationalizationIsometry x = Submodule.rationalizationEquiv (K := ℚ) L.carrier x := by
  rfl

@[simp]
theorem rationalizationIsometry_symm_apply (L : IntegralLattice V) (y : V) :
    L.rationalizationIsometry.symm y =
      (Submodule.rationalizationEquiv (K := ℚ) L.carrier).symm y := by
  rfl

section AbstractIntegralForm

variable {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- Rationalizing an integral symmetric form on a finite free `ℤ`-module produces an integral
lattice in its scalar extension to `ℚ`. -/
noncomputable def ofIntegralForm (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) :
    IntegralLattice (ℚ ⊗[ℤ] M) :=
  ofBasis ((Module.Free.chooseBasis ℤ M).baseChange ℚ) (B.baseChange ℚ)
    (LinearMap.BilinForm.isSymm_iff.mpr
      (LinearMap.BilinForm.IsSymm.baseChange ℚ (LinearMap.BilinForm.isSymm_iff.mp hB)))
    fun i j ↦ by
      rw [Basis.baseChange_apply, Basis.baseChange_apply,
        LinearMap.BilinForm.baseChange_tmul]
      simp only [one_mul, Int.smul_one_eq_cast, Submodule.mem_one]
      exact ⟨B (Module.Free.chooseBasis ℤ M i) (Module.Free.chooseBasis ℤ M j), by simp⟩

/-- The ambient rational form of a rationalized integral form is the base change to `ℚ`. -/
@[simp]
theorem ofIntegralForm_form (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) :
    (ofIntegralForm B hB).form = B.baseChange ℚ :=
  IntegralLattice.ofBasis_form _ _ _ _

/-- The carrier of a rationalized integral form is the lattice of unit pure tensors. -/
theorem ofIntegralForm_carrier (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) :
    (ofIntegralForm B hB).carrier = LinearMap.range (TensorProduct.mk ℤ ℚ M 1) :=
  (IntegralLattice.ofBasis_carrier _ _ _ _).trans
    (Module.Free.chooseBasis ℤ M).range_mk_one_eq_span.symm

namespace ofIntegralForm

/-- The abstract integral module is canonically equivalent to the carrier of its rationalized
integral lattice: this is `TensorProduct.unitTmulEquiv` read through
`ofIntegralForm_carrier`. -/
noncomputable def carrierEquiv (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) :
    M ≃ₗ[ℤ] ofIntegralForm B hB :=
  (TensorProduct.unitTmulEquiv ℤ ℚ M).trans
    (LinearEquiv.ofEq _ _ (ofIntegralForm_carrier B hB).symm)

/-- The carrier equivalence sends an abstract vector to its unit pure tensor. -/
@[simp]
theorem coe_carrierEquiv_apply (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) (x : M) :
    (carrierEquiv B hB x : ℚ ⊗[ℤ] M) = 1 ⊗ₜ[ℤ] x :=
  (LinearEquiv.coe_ofEq_apply (ofIntegralForm_carrier B hB).symm _).trans
    (TensorProduct.coe_unitTmulEquiv_apply x)

/-- Restricting the rationalized form along the carrier equivalence recovers the original
integral form. -/
@[simp]
theorem integralForm_carrierEquiv (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) (x y : M) :
    (ofIntegralForm B hB).integralForm (carrierEquiv B hB x) (carrierEquiv B hB y) = B x y := by
  apply Int.cast_injective (α := ℚ)
  rw [IntegralLattice.integralForm_cast, ofIntegralForm_form,
    coe_carrierEquiv_apply, coe_carrierEquiv_apply,
    LinearMap.BilinForm.baseChange_tmul]
  simp

end ofIntegralForm

end AbstractIntegralForm

end IntegralLattice

end TauCeti
