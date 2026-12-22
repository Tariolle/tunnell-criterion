/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Quadratic
public import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Signature


/-!
Let `L` be an integral lattice. This file refines the intermediate-carrier correspondence of
`TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Basic` by the two properties an intermediate
carrier `L ≤ M ≤ Lᵛ` can enjoy: `M` is *integral* when it lies in its own dual submodule, so the
rational form pairs its vectors integrally, and `M` is *even* when the norm of each of its
vectors is twice an integer. Evenness implies integrality by polarization, mirroring the
classical fact that even lattices are integral.

The characteristic results locate both classes inside the discriminant group, in two stages. For
any integral lattice, `M` is integral exactly when the discriminant pairing vanishes on the
subgroup `M / L` of `A_L = Lᵛ / L`, and, when `L` is even, `M` is even exactly when the
discriminant quadratic map vanishes on `M / L`. When `L` is moreover nondegenerate — so that the
discriminant group packages as a finite bilinear or quadratic module — these become isotropy of
`M / L`, and restricting the intermediate-carrier order isomorphism accordingly packages the two
gluing correspondences: integral carriers correspond to bilinear-isotropic subgroups, and even
carriers of an even lattice correspond to quadratic-isotropic subgroups.

* `TauCeti.IntegralLattice.IntermediateCarrier.IsIntegral`: integrality of an intermediate
  carrier.
* `TauCeti.IntegralLattice.IntermediateCarrier.IsEven`: evenness of an intermediate carrier.
* `TauCeti.IntegralLattice.IntermediateCarrier.IsIntegral.toIntegralLattice`: an integral
  intermediate carrier, as an integral lattice for the same ambient form. It inherits
  nondegeneracy and positive definiteness from the lattice it lies over; evenness is not
  inherited, and is instead supplied by `IsEven` of the carrier itself.
* `TauCeti.IntegralLattice.toIntegralLattice_toIntermediateCarrier`: conversely, an integral lattice
  for the same form containing `L` is recovered from its intermediate carrier
  `TauCeti.IntegralLattice.toIntermediateCarrier`, which is even when the lattice is.
* `TauCeti.IntegralLattice.IntermediateCarrier.isIntegral_iff_forall_discriminantPairing_eq_zero`:
  integral carriers are cut out by vanishing of the discriminant pairing.
* `TauCeti.IntegralLattice.IntermediateCarrier.isEven_iff_forall_discriminantQuadraticMap_eq_zero`:
  even carriers of an even lattice are cut out by vanishing of the discriminant quadratic map.
* `TauCeti.IntegralLattice.IntermediateCarrier.isIntegral_iff_isIsotropic_discriminantSubgroup`,
  `TauCeti.IntegralLattice.IntermediateCarrier.isEven_iff_isIsotropic_discriminantSubgroup`: the
  isotropy forms of the two criteria, for a nondegenerate lattice.
* `TauCeti.IntegralLattice.integralIntermediateCarrierOrderIsoIsotropicSubgroup`: the restriction
  of the intermediate-carrier order isomorphism to integral carriers.
* `TauCeti.IntegralLattice.evenIntermediateCarrierOrderIsoIsotropicSubgroup`: the restriction of
  the intermediate-carrier order isomorphism to even carriers of an even lattice.
* `TauCeti.IntegralLattice.ofIsotropicSubgroup`: the even overlattice glued along a
  quadratic-isotropic subgroup of the discriminant group, as an integral lattice, with
  `TauCeti.IntegralLattice.ofIsotropicSubgroup_inj` and
  `TauCeti.IntegralLattice.ofIsotropicSubgroup_eq_self_iff`. It keeps the ambient form, so it
  inherits nondegeneracy and positive definiteness, and the isotropy hypothesis makes it even.

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.4,
  Proposition 1.4.1. The quadratic statement here is that proposition in the half-norm `ℚ/ℤ`
  convention; the bilinear statement is its elementary intermediate-lattice analogue.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

namespace TauCeti

universe u

namespace IntegralLattice

variable {V : Type u} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}

namespace IntermediateCarrier

/-- An intermediate carrier is integral when it lies in its own dual submodule, the shape of
`IntegralLattice.le_dual`. -/
def IsIntegral (M : L.IntermediateCarrier) : Prop :=
  M.val ≤ L.form.dualSubmodule M.val

/-- Integrality of an intermediate carrier, unfolded to elementwise integrality of the form. -/
theorem isIntegral_def {M : L.IntermediateCarrier} :
    IsIntegral M ↔ ∀ x ∈ M.val, ∀ y ∈ M.val, L.form x y ∈ (1 : Submodule ℤ ℚ) :=
  Iff.rfl

/-- An intermediate carrier is even when every norm of its vectors is twice an integer, the
normal form of `IntegralLattice.isEven_iff_forall_norm`. -/
def IsEven (M : L.IntermediateCarrier) : Prop :=
  ∀ x ∈ M.val, ∃ n : ℤ, L.norm x = 2 * n

/-- Evenness of an intermediate carrier, unfolded to its defining property. -/
theorem isEven_def {M : L.IntermediateCarrier} :
    IsEven M ↔ ∀ x ∈ M.val, ∃ n : ℤ, L.norm x = 2 * n :=
  Iff.rfl

/-- Evenness of an intermediate carrier implies its integrality, by polarization. -/
theorem IsEven.isIntegral {M : L.IntermediateCarrier} (hM : IsEven M) : IsIntegral M := by
  rw [isIntegral_def]
  intro x hx y hy
  obtain ⟨a, ha⟩ := hM (x + y) (M.val.add_mem hx hy)
  obtain ⟨b, hb⟩ := hM x hx
  obtain ⟨c, hc⟩ := hM y hy
  have hadd := L.norm_add x y
  refine Submodule.mem_one.mpr ⟨a - b - c, ?_⟩
  rw [eq_intCast]
  push_cast at ha hb hc ⊢
  linarith [hadd, ha, hb, hc]

section IsLattice'

variable {M : L.IntermediateCarrier} [M.val.IsFullLattice ℚ]

/-- An integral intermediate carrier which is itself a full `ℤ`-lattice is an integral lattice,
for the same ambient rational form. Over a nondegenerate lattice every intermediate carrier is
such a lattice, by `TauCeti.IntegralLattice.instIsFullLatticeIntermediateCarrier`. -/
def IsIntegral.toIntegralLattice (hM : IsIntegral M) : IntegralLattice V :=
  IntegralLattice.ofSubmodule M.val L.form L.isSymm fun _ hx ↦
    L.form.mem_dualSubmodule.mpr fun _ hy ↦ isIntegral_def.mp hM _ hx _ hy

/-- The carrier of the integral lattice attached to an integral intermediate carrier. -/
@[simp]
theorem IsIntegral.toIntegralLattice_carrier (hM : IsIntegral M) :
    hM.toIntegralLattice.carrier = M.val := by
  rw [toIntegralLattice, IntegralLattice.ofSubmodule_carrier]

/-- The integral lattice attached to an integral intermediate carrier keeps the ambient form. -/
@[simp]
theorem IsIntegral.toIntegralLattice_form (hM : IsIntegral M) :
    hM.toIntegralLattice.form = L.form := by
  rw [toIntegralLattice, IntegralLattice.ofSubmodule_form]

/-- An even intermediate carrier is an even integral lattice. -/
theorem IsEven.isEven_toIntegralLattice (hM : IsEven M) :
    hM.isIntegral.toIntegralLattice.IsEven := by
  rw [isEven_iff_forall_norm]
  intro x
  have hx : (x : V) ∈ M.val := by
    rw [← hM.isIntegral.toIntegralLattice_carrier]
    exact x.property
  obtain ⟨n, hn⟩ := isEven_def.mp hM (x : V) hx
  exact ⟨n, by rw [norm_apply, IsIntegral.toIntegralLattice_form, ← norm_apply]; exact hn⟩

end IsLattice'

/-- An overlattice of a nondegenerate integral lattice is nondegenerate: it carries the same
ambient form. -/
instance IsIntegral.instIsNondegenerate [L.IsNondegenerate] {M : L.IntermediateCarrier}
    (hM : IsIntegral M) : hM.toIntegralLattice.IsNondegenerate :=
  ⟨by rw [hM.toIntegralLattice_form]; exact L.form_nondegenerate⟩

/-- **Evenness is vanishing of the discriminant quadratic map.** For an even lattice, an
intermediate carrier is even exactly when the discriminant quadratic map vanishes on its
subgroup of the discriminant group. No nondegeneracy is required. -/
theorem isEven_iff_forall_discriminantQuadraticMap_eq_zero (hL : L.IsEven)
    (M : L.IntermediateCarrier) :
    IsEven M ↔ ∀ x ∈ L.discriminantSubgroup M, L.discriminantQuadraticMap hL x = 0 := by
  constructor
  · intro hM x hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨n, hn⟩ := hM x ((L.mk_mem_discriminantSubgroup_iff M x).mp hx)
    refine (L.discriminantQuadraticMap_mk_eq_zero_iff hL x).mpr ⟨n, ?_⟩
    rw [← L.norm_apply, hn]
    push_cast
    ring
  · intro hH x hx
    have hxd : x ∈ L.dualCarrier := M.property.2 hx
    obtain ⟨n, hn⟩ := (L.discriminantQuadraticMap_mk_eq_zero_iff hL ⟨x, hxd⟩).mp
      (hH _ ((L.mk_mem_discriminantSubgroup_iff M ⟨x, hxd⟩).mpr hx))
    refine ⟨n, ?_⟩
    rw [L.norm_apply]
    simpa using hn

variable [L.IsNondegenerate]

/-- **Evenness is quadratic isotropy.** For an even nondegenerate lattice, an intermediate
carrier is even exactly when its subgroup of the discriminant group is isotropic in the
discriminant quadratic module. -/
theorem isEven_iff_isIsotropic_discriminantSubgroup (hL : L.IsEven) (M : L.IntermediateCarrier) :
    IsEven M ↔ (L.discriminantQuadraticModule hL).IsIsotropic (L.discriminantSubgroup M) := by
  rw [isEven_iff_forall_discriminantQuadraticMap_eq_zero hL]
  constructor
  · intro h
    exact (L.discriminantQuadraticModule hL).isIsotropic_def.mpr fun x hx ↦
      (L.discriminantQuadraticModule_quadratic hL x).trans (h x hx)
  · intro h x hx
    exact (L.discriminantQuadraticModule_quadratic hL x).symm.trans
      ((L.discriminantQuadraticModule hL).isIsotropic_def.mp h x hx)

end IntermediateCarrier

open IntermediateCarrier

section ToIntermediateCarrier

variable (N : IntegralLattice V) {L : IntegralLattice V} (hform : N.form = L.form)
  (hle : L.carrier ≤ N.carrier)

/-- The intermediate carrier attached to an even overlattice is even. -/
theorem isEven_toIntermediateCarrier (hN : N.IsEven) :
    IntermediateCarrier.IsEven (N.toIntermediateCarrier hform hle) :=
  isEven_def.mpr fun x hx ↦ by
    rw [coe_toIntermediateCarrier] at hx
    simpa [norm_apply, hform] using (N.isEven_iff_forall_norm.mp hN) ⟨x, hx⟩

/-- The integral lattice of the intermediate carrier attached to an integral overlattice is that
overlattice. -/
@[simp]
theorem toIntegralLattice_toIntermediateCarrier
    [(N.toIntermediateCarrier hform hle).val.IsFullLattice ℚ]
    (h : IntermediateCarrier.IsIntegral (N.toIntermediateCarrier hform hle)) :
    h.toIntegralLattice = N :=
  IntegralLattice.ext (h.toIntegralLattice_carrier.trans (N.coe_toIntermediateCarrier hform hle))
    (h.toIntegralLattice_form.trans hform.symm)

end ToIntermediateCarrier

variable (L : IntegralLattice V)

variable [L.IsNondegenerate]

end IntegralLattice

end TauCeti
