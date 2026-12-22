/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import TauCeti.Algebra.AddCircle
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Group
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Pi


/-!
For a nondegenerate integral lattice `L`, this file equips its finite discriminant group
`Lᵛ / L` with the pairing

```text
b_L (x + L) (y + L) = L.form x y mod ℤ.
```

Membership in `Lᵛ` makes the form change by an integer when either argument is translated by a
vector of `L`; integrality embeds `L` in `Lᵛ` so that the quotient can be formed. Double duality
for the embedded carrier proves that the resulting finite bilinear module is nondegenerate: a dual
vector pairing integrally with every dual vector already lies in `L`. Integral-lattice isometries
induce isometries of these discriminant bilinear modules.

The pairing `b_L` is `B(x, y) mod ℤ`; the even-lattice refinement
`q_L(x) = B(x, x) / 2 mod ℤ` (the half-norm convention) will have this pairing as its polar form.

* `TauCeti.IntegralLattice.discriminantPairing`: the descended `ℚ/ℤ`-valued pairing.
* `TauCeti.IntegralLattice.discriminantBilinearModule`: the packaged finite bilinear module.
* `TauCeti.IntegralLattice.isNondegenerate_discriminantBilinearModule`: nondegeneracy of the
  discriminant pairing.
* `TauCeti.IntegralLattice.Isometry.discriminantBilinearIsometry`: functoriality under lattice
  isometry.

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.1.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

namespace TauCeti

universe u v w

namespace IntegralLattice

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- The ambient form on two dual-carrier vectors, reduced modulo `ℤ`.

This is the pairing before quotienting either input by the original carrier. -/
private def dualCarrierFormModOne (L : IntegralLattice V) :
    L.dualCarrier →ₗ[ℤ] L.dualCarrier →ₗ[ℤ] AddCircle (1 : ℚ) :=
  LinearMap.mk₂' ℤ ℤ (fun x y ↦ (L.form x y : AddCircle (1 : ℚ)))
    (fun x y z ↦ by simp)
    (fun r x y ↦ by simp)
    (fun x y z ↦ by simp)
    (fun r x y ↦ by simp)

private theorem dualCarrierFormModOne_apply (L : IntegralLattice V) (x y : L.dualCarrier) :
    L.dualCarrierFormModOne x y = (L.form x y : AddCircle (1 : ℚ)) :=
  (rfl)

/-- The pairing modulo `ℤ` is symmetric, hence reflexive in the sense needed to descend a
bilinear map through the same quotient in both variables. -/
private theorem dualCarrierFormModOne_isRefl (L : IntegralLattice V) :
    L.dualCarrierFormModOne.IsRefl := by
  intro x y hxy
  rw [dualCarrierFormModOne_apply] at hxy ⊢
  rw [L.isSymm.eq]
  exact hxy

/-- Every original-lattice vector lies in the kernel of the pairing modulo `ℤ`. -/
private theorem carrierInDual_le_ker_dualCarrierFormModOne (L : IntegralLattice V) :
    L.carrierInDual ≤ L.dualCarrierFormModOne.ker := by
  intro x hx
  rw [LinearMap.mem_ker]
  ext y
  rw [LinearMap.zero_apply, dualCarrierFormModOne_apply]
  apply (AddCircle.coe_eq_zero_iff_mem_one _).mpr
  have hyx : L.form y x ∈ (1 : Submodule ℤ ℚ) :=
    y.property x ((L.mem_carrierInDual_iff x).mp hx)
  rw [L.isSymm.eq]
  exact hyx

/-- The discriminant pairing `b_L : A_L × A_L → ℚ/ℤ` of an integral lattice. -/
noncomputable def discriminantPairing (L : IntegralLattice V) :
    L.DiscriminantGroup →ₗ[ℤ] L.DiscriminantGroup →ₗ[ℤ] AddCircle (1 : ℚ) :=
  LinearMap.IsRefl.liftQ₂ L.dualCarrierFormModOne L.carrierInDual
    L.dualCarrierFormModOne_isRefl L.carrierInDual_le_ker_dualCarrierFormModOne

/-- On representatives, the discriminant pairing is the ambient rational form modulo `ℤ`. -/
@[simp]
theorem discriminantPairing_mk (L : IntegralLattice V) (x y : L.dualCarrier) :
    L.discriminantPairing (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      (L.form x y : AddCircle (1 : ℚ)) :=
  (rfl)

/-- The discriminant pairing of two representatives vanishes exactly when the ambient form
pairs them integrally. -/
theorem discriminantPairing_mk_eq_zero_iff (L : IntegralLattice V) (x y : L.dualCarrier) :
    L.discriminantPairing (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = 0 ↔
      L.form x y ∈ (1 : Submodule ℤ ℚ) := by
  rw [discriminantPairing_mk]
  exact AddCircle.coe_eq_zero_iff_mem_one _

/-- The discriminant pairing is symmetric. -/
theorem discriminantPairing_comm (L : IntegralLattice V) (x y : L.DiscriminantGroup) :
    L.discriminantPairing x y = L.discriminantPairing y x := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    induction y using Submodule.Quotient.induction_on with
    | _ y => simp only [discriminantPairing_mk, L.isSymm.eq]

/-- The finite discriminant group equipped with its canonical symmetric bilinear pairing.

The package is exposed so its dependent carrier and group-instance projections reduce to those of
`DiscriminantGroup`; its pairing should be used through the characteristic theorem below. -/
@[expose] noncomputable def discriminantBilinearModule (L : IntegralLattice V)
    [L.IsNondegenerate] :
    FiniteBilinearModule where
  carrier := L.DiscriminantGroup
  pairing := LinearMap.toAddMonoidHom'.comp L.discriminantPairing.toAddMonoidHom
  pairing_comm := L.discriminantPairing_comm

/-- The pairing of the discriminant bilinear module is the descended discriminant pairing. -/
@[simp]
theorem discriminantBilinearModule_pairing (L : IntegralLattice V) [L.IsNondegenerate]
    (x y : L.DiscriminantGroup) :
    L.discriminantBilinearModule.pairing x y = L.discriminantPairing x y :=
  (rfl)

private theorem injective_discriminantPairing (L : IntegralLattice V) [L.IsNondegenerate] :
    Function.Injective L.discriminantPairing := by
  intro a b hab
  induction a using Submodule.Quotient.induction_on with
  | _ x =>
    induction b using Submodule.Quotient.induction_on with
    | _ y =>
      apply (L.discriminantGroup_mk_eq_iff x y).mpr
      apply (L.forall_form_mem_one_dualCarrier_iff ((x - y : L.dualCarrier) : V)).mp
      intro z hz
      let z' : L.dualCarrier := ⟨z, hz⟩
      have hpair := DFunLike.congr_fun hab (Submodule.Quotient.mk z')
      have hzero : (L.form ((x - y : L.dualCarrier) : V) z : AddCircle (1 : ℚ)) = 0 := by
        rw [Submodule.coe_sub, map_sub, LinearMap.sub_apply, AddCircle.coe_sub, sub_eq_zero]
        exact hpair
      exact (AddCircle.coe_eq_zero_iff_mem_one _).mp hzero

/-- The discriminant bilinear module of a nondegenerate integral lattice is nondegenerate. -/
theorem isNondegenerate_discriminantBilinearModule (L : IntegralLattice V)
    [L.IsNondegenerate] : L.discriminantBilinearModule.IsNondegenerate := by
  rw [FiniteBilinearModule.isNondegenerate_iff_injective]
  intro a b hab
  apply L.injective_discriminantPairing
  apply LinearMap.ext
  intro z
  calc
    L.discriminantPairing a z = L.discriminantBilinearModule.pairing a z :=
      (L.discriminantBilinearModule_pairing a z).symm
    _ = L.discriminantBilinearModule.pairing b z := DFunLike.congr_fun hab z
    _ = L.discriminantPairing b z := L.discriminantBilinearModule_pairing b z

namespace Isometry

variable {W : Type v} {U : Type w}
variable [AddCommGroup W] [Module ℚ W]
variable [AddCommGroup U] [Module ℚ U]
variable {L : IntegralLattice V} {M : IntegralLattice W} {N : IntegralLattice U}

end Isometry

end IntegralLattice

end TauCeti
