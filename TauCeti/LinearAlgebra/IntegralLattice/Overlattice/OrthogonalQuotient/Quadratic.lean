/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Dual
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
Let `L` be an even nondegenerate integral lattice and let `L ≤ M ≤ Lᵛ` be an even intermediate
carrier, that is an even overlattice of `L` inside the common rational ambient space. The
correspondence of `TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Isotropic` attaches to `M`
the subgroup `H = M / L` of the discriminant group `A_L = Lᵛ / L`, and evenness of `M` is exactly
isotropy of `H` for the discriminant quadratic form. This file computes the discriminant quadratic
module of `M` itself:

```text
A_M ≅ H⊥ / H,   H = M / L ≤ A_L.
```

This is the last step of Nikulin's gluing recipe, and it is what identifies the discriminant form
of a glued lattice without recomputing a dual lattice from scratch. The proof is the composite

```text
Mᵛ ↪ Lᵛ ↠ A_L,
```

which lands in `H⊥` because the dual of an intermediate carrier corresponds to the orthogonal
complement of its subgroup, is surjective onto `H⊥` for the same reason, and whose fibre over `H`
is exactly `M`. The composite therefore descends to an additive bijection `A_M ≃ H⊥ / H`, and it
preserves the half-norm quadratic form because both sides are represented by `B(x, x) / 2` modulo
`ℤ` at the same ambient vector `x`.

Two consequences are recorded. The order of `H⊥ / H` is the discriminant of `M`, and `M` is
unimodular exactly when `H⊥ / H` is trivial — the quotient-side reading of the Lagrangian
criterion of `TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Dual`. The isometry is also
restated for the overlattice `L_H` glued along a quadratic-isotropic subgroup `H ≤ A_L`, which is
the form in which the ADE glue calculations use it.

The comparison is natural. An isometry `e : L ≅ L'` transports the intermediate carrier `M`, and
also restricts to an isometry of the overlattices themselves; the discriminant subgroups and their
orthogonal complements correspond under the induced isometry of discriminant modules, and the
square built from the two comparison isometries commutes.

The bilinear analogue, for a merely integral overlattice of a lattice that need not be even, is
`TauCeti.LinearAlgebra.IntegralLattice.Overlattice.OrthogonalQuotient.Bilinear`; the discriminant
class of a dual vector of `M`, which both comparisons are built from, is defined in
`TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Dual`.

* `TauCeti.IntegralLattice.IntermediateCarrier.discriminantOrthogonalQuotientIsometry`: the
  isometry `A_M ≅ H⊥ / H` of finite quadratic modules.
* `TauCeti.IntegralLattice.IntermediateCarrier.discriminantOrthogonalQuotientIsometry_mk`: its
  value on the class of a vector of `Mᵛ`.
* `TauCeti.IntegralLattice.IntermediateCarrier.natCard_orthogonalQuotient`: the order of
  `H⊥ / H` is the discriminant of `M`.
* `TauCeti.IntegralLattice.IntermediateCarrier.subsingleton_orthogonalQuotient_iff_isUnimodular`:
  `M` is unimodular exactly when `H⊥ / H` is trivial.
* `TauCeti.IntegralLattice.Isometry.discriminantOrthogonalQuotientIsometry_naturality`: the
  comparison isometry is natural under a lattice isometry.
* `TauCeti.IntegralLattice.discriminantOrthogonalQuotientIsometryOfSubgroup`: the same isometry
  read as `A_(L_H) ≅ H⊥ / H` for a quadratic-isotropic subgroup `H` of `A_L`.

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.4,
  Proposition 1.4.1, stated there in the full-norm `ℚ/2ℤ` convention.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

namespace TauCeti

universe u

namespace IntegralLattice

variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable {L : IntegralLattice V} [L.IsNondegenerate] {M : L.IntermediateCarrier}

namespace IntermediateCarrier

/-! ## The comparison isometry -/

variable (hL : L.IsEven) (hM : IsEven M)

/-- The homomorphism `Mᵛ → H⊥ / H` sending a dual vector of `M` to the class of its discriminant
class in `A_L`. -/
private noncomputable def dualCarrierToOrthogonalQuotient :
    hM.isIntegral.toIntegralLattice.dualCarrier →+
      (L.discriminantQuadraticModule hL).orthogonalQuotient (L.discriminantSubgroup M)
        ((isEven_iff_isIsotropic_discriminantSubgroup hL M).mp hM) :=
  ((L.discriminantQuadraticModule hL).orthogonalQuotientMk _
      ((isEven_iff_isIsotropic_discriminantSubgroup hL M).mp hM)).comp
    (AddMonoidHom.codRestrict hM.isIntegral.dualClassHom.toAddMonoidHom
      (L.discriminantBilinearModule.orthogonalComplement (L.discriminantSubgroup M))
      hM.isIntegral.dualClassHom_mem_orthogonalComplement)

/-- The homomorphism `Mᵛ → H⊥ / H` unfolded on a vector of `Mᵛ`. -/
private theorem dualCarrierToOrthogonalQuotient_apply
    (y : hM.isIntegral.toIntegralLattice.dualCarrier) :
    dualCarrierToOrthogonalQuotient hL hM y =
      (L.discriminantQuadraticModule hL).orthogonalQuotientMk _
        ((isEven_iff_isIsotropic_discriminantSubgroup hL M).mp hM)
        ⟨hM.isIntegral.dualClassHom y,
          hM.isIntegral.dualClassHom_mem_orthogonalComplement y⟩ := (rfl)

/-- A dual vector of `M` has trivial class in `H⊥ / H` exactly when it already lies in `M`. -/
private theorem dualCarrierToOrthogonalQuotient_eq_zero_iff
    (y : hM.isIntegral.toIntegralLattice.dualCarrier) :
    dualCarrierToOrthogonalQuotient hL hM y = 0 ↔ (y : V) ∈ M.val :=
  ((L.discriminantQuadraticModule hL).orthogonalQuotientMk_eq_zero_iff
      (L.discriminantSubgroup M) ((isEven_iff_isIsotropic_discriminantSubgroup hL M).mp hM)
      ⟨hM.isIntegral.dualClassHom y,
        hM.isIntegral.dualClassHom_mem_orthogonalComplement y⟩).trans (by
    -- Remove the exposed discriminant-module carrier and orthogonal-complement subtype projections.
    change hM.isIntegral.dualClassHom y ∈ L.discriminantSubgroup M ↔ (y : V) ∈ M.val
    rw [hM.isIntegral.dualClassHom_apply]
    exact L.mk_mem_discriminantSubgroup_iff M _)

/-- The induced homomorphism `A_M → H⊥ / H` on the discriminant group of the overlattice. -/
private noncomputable def discriminantOrthogonalQuotientHom :
    hM.isIntegral.toIntegralLattice.DiscriminantGroup →ₗ[ℤ]
      (L.discriminantQuadraticModule hL).orthogonalQuotient (L.discriminantSubgroup M)
        ((isEven_iff_isIsotropic_discriminantSubgroup hL M).mp hM) :=
  Submodule.liftQ _ (dualCarrierToOrthogonalQuotient hL hM).toIntLinearMap (by
    intro y hy
    rw [LinearMap.mem_ker]
    refine (dualCarrierToOrthogonalQuotient_eq_zero_iff hL hM y).mpr ?_
    rw [← hM.isIntegral.toIntegralLattice_carrier]
    exact (hM.isIntegral.toIntegralLattice.mem_carrierInDual_iff y).mp hy)

/-- The induced homomorphism on `A_M` is computed by its representative homomorphism. -/
private theorem discriminantOrthogonalQuotientHom_mk
    (y : hM.isIntegral.toIntegralLattice.dualCarrier) :
    discriminantOrthogonalQuotientHom hL hM (Submodule.Quotient.mk y) =
      dualCarrierToOrthogonalQuotient hL hM y := (rfl)

/-- A vector of `Mᵛ` whose discriminant class lies in `H` already lies in `M`, so the induced
homomorphism is injective. -/
private theorem discriminantOrthogonalQuotientHom_injective :
    Function.Injective (discriminantOrthogonalQuotientHom hL hM) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_
  induction a using Submodule.Quotient.induction_on with
  | _ y =>
    rw [discriminantOrthogonalQuotientHom_mk,
      dualCarrierToOrthogonalQuotient_eq_zero_iff] at ha
    rw [Submodule.Quotient.mk_eq_zero, hM.isIntegral.toIntegralLattice.mem_carrierInDual_iff,
      hM.isIntegral.toIntegralLattice_carrier]
    exact ha

/-- Every class of `H⊥` is the discriminant class of a vector of `Mᵛ`, so the induced
homomorphism is surjective. -/
private theorem discriminantOrthogonalQuotientHom_surjective :
    Function.Surjective (discriminantOrthogonalQuotientHom hL hM) := by
  intro q
  obtain ⟨z, rfl⟩ := (L.discriminantQuadraticModule hL).orthogonalQuotientMk_surjective
    (L.discriminantSubgroup M) ((isEven_iff_isIsotropic_discriminantSubgroup hL M).mp hM) q
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective L.carrierInDual z.val
  have hxdual : (x : V) ∈ (dual M).val := by
    refine (L.mk_mem_discriminantSubgroup_iff (dual M) x).mp ?_
    rw [discriminantSubgroup_dual, hx]
    exact z.property
  have hy : (x : V) ∈ hM.isIntegral.toIntegralLattice.dualCarrier := by
    rw [hM.isIntegral.toIntegralLattice_dualCarrier]
    exact hxdual
  have hclass : hM.isIntegral.dualClassHom ⟨(x : V), hy⟩ = z.val := by
    rw [hM.isIntegral.dualClassHom_apply]
    exact hx
  refine ⟨Submodule.Quotient.mk ⟨(x : V), hy⟩, ?_⟩
  rw [discriminantOrthogonalQuotientHom_mk, dualCarrierToOrthogonalQuotient_apply]
  exact congrArg _ (Subtype.ext hclass)

/-- The quadratic value in `H⊥ / H` of the class of a dual vector of `M` is the ambient
half-norm. -/
private theorem quadratic_dualCarrierToOrthogonalQuotient
    (y : hM.isIntegral.toIntegralLattice.dualCarrier) :
    ((L.discriminantQuadraticModule hL).orthogonalQuotient (L.discriminantSubgroup M)
        ((isEven_iff_isIsotropic_discriminantSubgroup hL M).mp hM)).quadratic
        (dualCarrierToOrthogonalQuotient hL hM y) =
      ((L.form y y / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [dualCarrierToOrthogonalQuotient_apply]
  refine ((L.discriminantQuadraticModule hL).orthogonalQuotient_quadratic_mk
    (L.discriminantSubgroup M) ((isEven_iff_isIsotropic_discriminantSubgroup hL M).mp hM)
    _).trans ?_
  -- Remove the orthogonal-complement subtype projection from the quotient representative.
  change (L.discriminantQuadraticModule hL).quadratic (hM.isIntegral.dualClassHom y) = _
  rw [L.discriminantQuadraticModule_quadratic]
  rw [hM.isIntegral.dualClassHom_apply]
  exact L.discriminantQuadraticMap_mk hL
    ⟨(y : V), hM.isIntegral.dualCarrier_le y.property⟩

/-- The quadratic value in `A_M` of the class of a dual vector of `M` is the ambient
half-norm. -/
theorem quadratic_discriminantQuadraticModule_toIntegralLattice_mk
    (y : hM.isIntegral.toIntegralLattice.dualCarrier) :
    (hM.isIntegral.toIntegralLattice.discriminantQuadraticModule
        hM.isEven_toIntegralLattice).quadratic (Submodule.Quotient.mk y) =
      ((L.form y y / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  rw [discriminantQuadraticModule_quadratic, discriminantQuadraticMap_mk,
    hM.isIntegral.toIntegralLattice_form]

/-- **The discriminant form of an even overlattice.** For an even overlattice `L ≤ M ≤ Lᵛ` with
subgroup `H = M / L` of the discriminant group of `L`, the discriminant quadratic module of `M`
is `H⊥ / H`.

This is Nikulin's Proposition 1.4.1, in the half-norm `ℚ/ℤ` convention. -/
noncomputable def discriminantOrthogonalQuotientIsometry :
    FiniteQuadraticModule.Isometry
      (hM.isIntegral.toIntegralLattice.discriminantQuadraticModule
        hM.isEven_toIntegralLattice)
      ((L.discriminantQuadraticModule hL).orthogonalQuotient (L.discriminantSubgroup M)
        ((isEven_iff_isIsotropic_discriminantSubgroup hL M).mp hM)) where
  toLinearEquiv :=
    LinearEquiv.ofBijective (discriminantOrthogonalQuotientHom hL hM)
      ⟨discriminantOrthogonalQuotientHom_injective hL hM,
        discriminantOrthogonalQuotientHom_surjective hL hM⟩
  map_app' a := by
    induction a using Submodule.Quotient.induction_on with
    | _ y =>
      exact (quadratic_dualCarrierToOrthogonalQuotient hL hM y).trans
        (quadratic_discriminantQuadraticModule_toIntegralLattice_mk hM y).symm

/-! ## Numerical consequences -/

end IntermediateCarrier

open IntermediateCarrier

/-! ## The comparison isometry read on subgroups -/

variable (L)

variable {L}

/-! ## Naturality under a lattice isometry -/

section Naturality

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {L' : IntegralLattice W} [L'.IsNondegenerate]

namespace Isometry

end Isometry

end Naturality

end IntegralLattice

end TauCeti
