/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Complement
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Operations
public import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Isotropic
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Cardinality
public import TauCeti.LinearAlgebra.IntegralLattice.Dual.Finiteness
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Int.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Gram
public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.LinearAlgebra.IntegralLattice.Signature
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.Scaling
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic


/-!
Let `L` be an integral lattice and let `L ≤ M ≤ Lᵛ` be an intermediate carrier. Its dual
submodule `Mᵛ = L.form.dualSubmodule M` is again intermediate: it is contained in `Lᵛ` because
`L ≤ M`, and it contains `L` because `M ≤ Lᵛ` and the form is symmetric. Passing to the dual is
therefore order-reversing on the interval of intermediate carriers, and is an involution when the
form is nondegenerate. This file identifies it under the correspondence with subgroups of the
discriminant group `A_L = Lᵛ / L`:

```text
Mᵛ / L = (M / L)⊥,   equivalently   (L_H)ᵛ = L_{H⊥}.
```

The proof is a calculation on representatives: a dual vector pairs integrally with every vector
of `M` exactly when its discriminant class kills the class of every such vector.

Three consequences follow. Double duality `(Mᵛ)ᵛ = M` is the double orthogonal complement of a
nondegenerate finite bilinear module. The orders of the two subgroups multiply to the order of
`A_L`. Most importantly, an intermediate carrier is unimodular — it equals its own dual submodule
— exactly when its subgroup of the discriminant group is Lagrangian. Combined with the
correspondence between even overlattices and quadratic-isotropic subgroups, this is the last step
of Nikulin's gluing recipe: gluing an even lattice along a Lagrangian isotropic subgroup produces
an even *unimodular* overlattice.

The construction is natural: it commutes with transport along a lattice isometry, and it is
computed componentwise on an orthogonal direct sum.

* `TauCeti.IntegralLattice.IntermediateCarrier.dual`: the dual of an intermediate carrier.
* `TauCeti.IntegralLattice.IntermediateCarrier.discriminantSubgroup_dual`: the subgroup attached
  to `Mᵛ` is the orthogonal complement of the subgroup attached to `M`.
* `TauCeti.IntegralLattice.dual_intermediateCarrierOfDiscriminantSubgroup`: the
  same statement read as `(L_H)ᵛ = L_{H⊥}`.
* `TauCeti.IntegralLattice.IntermediateCarrier.dual_dual`: double duality.
* `TauCeti.IntegralLattice.IntermediateCarrier.dual_eq_self_iff_isLagrangian`: the
  carrier-level criterion: an intermediate carrier satisfies `Mᵛ = M` exactly when its subgroup
  is Lagrangian.
* In the namespace `TauCeti.IntegralLattice.IntermediateCarrier.IsIntegral`, for an integral
  intermediate carrier `M`:
  * `isUnimodular_toIntegralLattice_iff_dual_eq_self`: the lattice carried by `M` is
    `IntegralLattice.IsUnimodular` exactly when `Mᵛ = M`;
  * `isUnimodular_toIntegralLattice_iff_isLagrangian`: the lattice carried by `M` is
    `IntegralLattice.IsUnimodular` exactly when its discriminant subgroup is Lagrangian.
* `TauCeti.IntegralLattice.dual_intermediateCarrierOfDiscriminantSubgroup_eq_self_iff`: the
  carrier-level criterion for `L_H`: `(L_H)ᵛ = L_H` exactly when `H = H⊥`.
* `TauCeti.IntegralLattice.isUnimodular_ofIsotropicSubgroup_iff_isLagrangian`: the glued even
  overlattice `L_H` is `IntegralLattice.IsUnimodular` exactly when `H` is Lagrangian.
* In the namespace `TauCeti.IntegralLattice`, for an integral lattice `N` for the form of `L`
  containing `L`:
  * `isUnimodular_iff_isLagrangian_discriminantSubgroup_toIntermediateCarrier`: `N` is unimodular
    exactly when `N / L` is Lagrangian;
  * `isLagrangian_discriminantSubgroup_toIntermediateCarrier_iff`: for an even `L`, `N` is even
    and unimodular exactly when `N / L` is a Lagrangian of the discriminant quadratic module.
* `TauCeti.IntegralLattice.IntermediateCarrier.mem_dualCarrier_orthogonalSum_iff`: a vector is a
  dual vector of an assembled overlattice exactly when both of its components are dual vectors of
  the two factors.

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.4,
  Proposition 1.4.1.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

namespace TauCeti

universe u v

namespace IntegralLattice

variable {V : Type u} {W : Type v} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {L : IntegralLattice V}

namespace IntermediateCarrier

/-! ## The dual of an intermediate carrier -/

/-- The dual submodule of an intermediate carrier `L ≤ M ≤ Lᵛ`, which is again an intermediate
carrier. -/
def dual (M : L.IntermediateCarrier) : L.IntermediateCarrier :=
  ⟨L.form.dualSubmodule M.val, by
      intro x hx y hy
      rw [L.isSymm.eq]
      exact M.property.2 hy x hx, by
      intro x hx y hy
      exact hx y (M.property.1 hy)⟩

/-- The underlying submodule of the dual carrier is the dual submodule. -/
@[simp]
theorem coe_dual (M : L.IntermediateCarrier) : (dual M).val = L.form.dualSubmodule M.val :=
  (rfl)

/-! ## The dual carrier and the orthogonal complement -/

/-- A discriminant class belongs to the subgroup of the dual carrier exactly when it is
orthogonal to the whole subgroup of the original carrier. -/
theorem mem_discriminantSubgroup_dual_iff (M : L.IntermediateCarrier)
    (a : L.DiscriminantGroup) :
    a ∈ L.discriminantSubgroup (dual M) ↔
      ∀ b ∈ L.discriminantSubgroup M, L.discriminantPairing a b = 0 := by
  induction a using Submodule.Quotient.induction_on with
  | _ x =>
    rw [L.mk_mem_discriminantSubgroup_iff, coe_dual,
      LinearMap.BilinForm.mem_dualSubmodule]
    constructor
    · intro hx b hb
      induction b using Submodule.Quotient.induction_on with
      | _ y =>
        exact (L.discriminantPairing_mk_eq_zero_iff x y).mpr
          (hx y ((L.mk_mem_discriminantSubgroup_iff M y).mp hb))
    · intro hx y hy
      have hyd : y ∈ L.dualCarrier := M.property.2 hy
      exact (L.discriminantPairing_mk_eq_zero_iff x ⟨y, hyd⟩).mp
        (hx _ ((L.mk_mem_discriminantSubgroup_iff M ⟨y, hyd⟩).mpr hy))

variable [L.IsNondegenerate]

/-- The dual carrier of the lattice carried by an integral intermediate carrier is the dual
intermediate carrier. -/
theorem IsIntegral.toIntegralLattice_dualCarrier {M : L.IntermediateCarrier} (hM : IsIntegral M) :
    hM.toIntegralLattice.dualCarrier = (dual M).val := by
  rw [coe_dual, IntegralLattice.dualCarrier, hM.toIntegralLattice_form,
    hM.toIntegralLattice_carrier]

/-- Since `L ≤ M`, the dual carrier of `M` is contained in the dual carrier of `L`. -/
theorem IsIntegral.dualCarrier_le {M : L.IntermediateCarrier} (hM : IsIntegral M) :
    hM.toIntegralLattice.dualCarrier ≤ L.dualCarrier := fun _ hx ↦
  (dual M).property.2 (by rwa [hM.toIntegralLattice_dualCarrier] at hx)

/-- **The dual of an intermediate carrier is the orthogonal complement of its subgroup.** Under
the correspondence between intermediate carriers and subgroups of the discriminant group, taking
the dual submodule corresponds to taking the orthogonal complement in the discriminant bilinear
module. -/
@[simp]
theorem discriminantSubgroup_dual (M : L.IntermediateCarrier) :
    L.discriminantSubgroup (dual M) =
      L.discriminantBilinearModule.orthogonalComplement (L.discriminantSubgroup M) := by
  refine AddSubgroup.ext fun a ↦ (mem_discriminantSubgroup_dual_iff M a).trans ?_
  refine ⟨fun h ↦ (L.discriminantBilinearModule.mem_orthogonalComplement_iff _ a).mpr
      fun b hb ↦ (L.discriminantBilinearModule_pairing a b).trans (h b hb), fun h b hb ↦ ?_⟩
  exact (L.discriminantBilinearModule_pairing a b).symm.trans
    ((L.discriminantBilinearModule.mem_orthogonalComplement_iff _ a).mp h b hb)

/-- The discriminant class in `A_L` of a vector of the dual carrier of an integral intermediate
carrier. -/
noncomputable def IsIntegral.dualClassHom {M : L.IntermediateCarrier} (hM : IsIntegral M) :
    hM.toIntegralLattice.dualCarrier →ₗ[ℤ] L.DiscriminantGroup :=
  L.carrierInDual.mkQ.comp (Submodule.inclusion hM.dualCarrier_le)

@[simp]
theorem IsIntegral.dualClassHom_apply {M : L.IntermediateCarrier} (hM : IsIntegral M)
    (y : hM.toIntegralLattice.dualCarrier) :
    hM.dualClassHom y = Submodule.Quotient.mk ⟨(y : V), hM.dualCarrier_le y.property⟩ := (rfl)

/-- The discriminant class of a vector of `Mᵛ` is orthogonal to `H = M / L`, because the dual
of an intermediate carrier corresponds to the orthogonal complement of its subgroup. -/
theorem IsIntegral.dualClassHom_mem_orthogonalComplement {M : L.IntermediateCarrier}
    (hM : IsIntegral M) (y : hM.toIntegralLattice.dualCarrier) :
    hM.dualClassHom y ∈
      L.discriminantBilinearModule.orthogonalComplement (L.discriminantSubgroup M) := by
  rw [← discriminantSubgroup_dual, hM.dualClassHom_apply]
  exact (L.mk_mem_discriminantSubgroup_iff (dual M) _).mpr
    (by rw [← hM.toIntegralLattice_dualCarrier]; exact y.property)

/-! ## Unimodular intermediate carriers and Lagrangian subgroups -/

end IntermediateCarrier

open IntermediateCarrier

section Subgroups

variable (L) [L.IsNondegenerate]

/-! ## The correspondence read on subgroups -/

end Subgroups

/-! ## Naturality -/

namespace Isometry

variable {M : IntegralLattice W}

end Isometry

/-! ## Orthogonal direct sums -/

section OrthogonalSum

variable {M : IntegralLattice W} [L.IsNondegenerate] [M.IsNondegenerate]
variable {P : L.IntermediateCarrier} {Q : M.IntermediateCarrier}

namespace IntermediateCarrier

end IntermediateCarrier

end OrthogonalSum

end IntegralLattice

end TauCeti
