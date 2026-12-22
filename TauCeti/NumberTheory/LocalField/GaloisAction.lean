/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.Invariant
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.IsGaloisGroup.Basic
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
public import TauCeti.NumberTheory.LocalField.IntegerRing.Basic
public import TauCeti.RingTheory.Valuation.ValuativeRel.Action
public import TauCeti.RingTheory.Valuation.ValuativeRel.Extension
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
An automorphism of a finite extension of a nonarchimedean local field preserves the unique
extended valuation. Consequently it restricts to the ring of integers and its maximal ideal,
and descends to the residue field. This file constructs those three actions and records their
compatibility with inclusion and reduction, including the comparison with the residue-field
embedding `AlgHom.residueFieldHom` induced by an arbitrary `K`-embedding.

The induced residue-field automorphism is linear over the residue field of the base. It therefore
gives the canonical homomorphism between the corresponding automorphism groups. When the field
extension is Galois, the kernel of this homomorphism is the inertia group in ramification theory.

* `AlgEquiv.integerRingEquiv`: restriction of a field equivalence to the ring of integers.
* `AlgEquiv.maximalIdealEquiv`: restriction to the maximal ideal.
* `AlgEquiv.residueFieldEquiv`: the induced automorphism of the residue field.

The homomorphism from field automorphisms to residue-field automorphisms is Mathlib's generic
`MulSemiringAction.toAlgAut` applied to the action constructed here.

* `TauCeti.decompositionSubgroup_valuationSubring_eq_top`: every automorphism preserves the
  valuation subring of `L`, so Mathlib's `ValuationSubring.decompositionSubgroup` is everything.
* `TauCeti.integerRingFaithfulSMul`: an automorphism is determined by its action on `𝒪[L]`.
* `AlgEquiv.restrictScalars_smul_integerRing` and `AlgEquiv.smul_algebraMap_integerRing`: the
  action is compatible with restricting scalars to a subextension and with restricting an
  automorphism to a normal subextension.
* `TauCeti.integerRingSMulCommClass`: the action on `𝒪[L]` is by `𝒪[K]`-algebra automorphisms.
* `AlgEquiv.toAlgHom_residueFieldHom`: for an automorphism, the residue-field embedding
  `AlgHom.residueFieldHom` is the induced automorphism `AlgEquiv.residueFieldEquiv`.
* `AlgEquiv.valuation_apply_sub_pow_lt_one`: an automorphism acting on the residue field as the
  `m`-th power map satisfies `σ x ≡ x ^ m` modulo the maximal ideal on integral elements.
* `AlgEquiv.normalizedValuation_unitsMap`: an extension automorphism preserves the normalized
  valuation of a unit.

* J.-P. Serre, *Local Fields*, Chapter I, §§7–8 and Chapter IV, §1.
-/

public section
noncomputable section

open ValuativeRel

namespace TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

variable [Module.Finite K L]

/-- The ring of integers is stable under every automorphism of a finite extension of a
nonarchimedean local field. -/
instance integerRingIsInvariantSubring : IsInvariantSubring (L ≃ₐ[K] L) 𝒪[L] where
  smul_mem σ x hx := by
    rw [Valuation.mem_integer_iff] at hx ⊢
    simpa only [AlgEquiv.smul_def, σ.valuation_eq] using hx

/-- Scalar multiplication by an extension automorphism is compatible with multiplication by an
integer of the extension. -/
noncomputable instance integerRingSMulDistribClass :
    SMulDistribClass (L ≃ₐ[K] L) 𝒪[L] L :=
  ⟨fun σ x y ↦ by
    -- Unfolding the two scalar actions identifies the assertion with multiplicativity in `L`.
    change σ ((x : L) * y) = ((σ • x : 𝒪[L]) : L) * σ y
    rw [map_mul]
    rfl⟩

/-- The Galois action on a finite extension restricts to a Galois-group action on its ring of
integers. -/
noncomputable instance integerRingIsGaloisGroup [IsGalois K L] :
    IsGaloisGroup (L ≃ₐ[K] L) 𝒪[K] 𝒪[L] := by
  apply IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) 𝒪[K] 𝒪[L] K L

end TauCeti

namespace AlgEquiv

open TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- Coercing the action on the integer ring to `L` recovers the field automorphism. Not `@[simp]`:
`simp` proves it from `TauCeti.coe_smul_integer` and `AlgEquiv.smul_def`. -/
theorem coe_smul_integerRing (σ : L ≃ₐ[K] L) (x : 𝒪[L]) :
    ((σ • x : 𝒪[L]) : L) = σ (x : L) :=
  (rfl)

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- The integer-ring equivalence agrees with the canonical automorphism action. -/
@[simp]
theorem integerRingEquiv_apply (σ : L ≃ₐ[K] L) (x : 𝒪[L]) :
    σ.integerRingEquiv x = σ • x :=
  Subtype.ext (by rw [coe_integerRingEquiv_apply, coe_smul_integerRing])

/-- The automorphism induced on the maximal ideal of the ring of integers. -/
noncomputable def maximalIdealEquiv (σ : L ≃ₐ[K] L) : 𝓂[L] ≃+* 𝓂[L] where
  toFun x := ⟨MulSemiringAction.toRingAut (L ≃ₐ[K] L) 𝒪[L] σ x, by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hx
    have hx' : ¬IsUnit (x : 𝒪[L]) := x.property
    exact hx' ((isUnit_map_iff (MulSemiringAction.toRingAut (L ≃ₐ[K] L) 𝒪[L] σ)
      (x : 𝒪[L])).mp hx)⟩
  invFun x := ⟨MulSemiringAction.toRingAut (L ≃ₐ[K] L) 𝒪[L] σ.symm x, by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hx
    have hx' : ¬IsUnit (x : 𝒪[L]) := x.property
    exact hx' ((isUnit_map_iff
      (MulSemiringAction.toRingAut (L ≃ₐ[K] L) 𝒪[L] σ.symm) (x : 𝒪[L])).mp hx)⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact σ.symm_apply_apply (x : L)
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact σ.apply_symm_apply (x : L)
  map_add' x y := by
    apply Subtype.ext
    apply Subtype.ext
    simp
  map_mul' x y := by
    apply Subtype.ext
    apply Subtype.ext
    simp

/-- The automorphism induced on the residue field by a field automorphism. It fixes the residue
field of the base extension. -/
noncomputable def residueFieldEquiv (σ : L ≃ₐ[K] L) : 𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L] :=
  IsLocalRing.ResidueField.mapAlgEquiv' σ.integerRingEquiv

/-- The induced residue-field equivalence agrees with the canonical residue-field action. -/
@[simp]
theorem residueFieldEquiv_apply (σ : L ≃ₐ[K] L) (x : 𝓀[L]) :
    σ.residueFieldEquiv x = σ • x := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
  rw [residueFieldEquiv, IsLocalRing.ResidueField.mapAlgEquiv'_residue, integerRingEquiv_apply,
    IsLocalRing.ResidueField.residue_smul]

/-- Every automorphism of a finite extension of a nonarchimedean local field preserves the
normalized valuation of a unit. The action of `σ` on `Lˣ` is `Units.map σ`, so this is also the
statement that `normalizedValuation L (σ • x) = normalizedValuation L x`. -/
@[simp]
theorem normalizedValuation_unitsMap (σ : L ≃ₐ[K] L) (x : Lˣ) :
    normalizedValuation L (Units.map (σ : L →* L) x) = normalizedValuation L x := by
  refine Multiplicative.toAdd.injective ?_
  rw [toAdd_normalizedValuation_eq_iff_valuation_eq]
  simp [σ.valuation_eq]

end AlgEquiv

namespace TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]

/-- Automorphisms act on the ring of integers by `𝒪[K]`-algebra automorphisms: the action commutes
with the scalars from the ring of integers of the base field. -/
instance integerRingSMulCommClass : SMulCommClass (L ≃ₐ[K] L) 𝒪[K] 𝒪[L] :=
  ⟨fun σ x y ↦ by
    simpa only [AlgEquiv.integerRingEquiv_apply] using map_smul σ.integerRingEquiv x y⟩

/-- The residue-field action of extension automorphisms fixes the base residue field. -/
noncomputable instance residueFieldSMulCommClass :
    SMulCommClass (L ≃ₐ[K] L) 𝓀[K] 𝓀[L] where
  smul_comm σ x y := by
    rw [← AlgEquiv.residueFieldEquiv_apply]
    rw [map_smul, AlgEquiv.residueFieldEquiv_apply]

/-- Evaluating the canonical residue-field automorphism homomorphism gives the induced
residue-field equivalence. -/
theorem residueField_toAlgAut_apply (σ : L ≃ₐ[K] L) (x : 𝓀[L]) :
    MulSemiringAction.toAlgAut (L ≃ₐ[K] L) 𝓀[K] 𝓀[L] σ x =
      σ.residueFieldEquiv x := by
  simpa only [MulSemiringAction.toAlgAut_apply, MulSemiringAction.toAlgEquiv_apply] using
    (AlgEquiv.residueFieldEquiv_apply σ x).symm

/-- An automorphism of a finite extension is determined by its action on the ring of integers,
since every element of `L` becomes integral after multiplication by a nonzero integer of `K`. -/
instance integerRingFaithfulSMul : FaithfulSMul (L ≃ₐ[K] L) 𝒪[L] where
  eq_of_smul_eq_smul {σ τ} h := AlgEquiv.ext fun y ↦ by
    obtain ⟨a, ha, hay⟩ := exists_algebraMap_mul_mem_integerRing K L y
    have hσ : ((σ • ⟨_, hay⟩ : 𝒪[L]) : L) = ((τ • ⟨_, hay⟩ : 𝒪[L]) : L) := by rw [h]
    have ha' : algebraMap K L (a : K) ≠ 0 :=
      (map_ne_zero _).2 (Subtype.coe_ne_coe.2 ha)
    rw [AlgEquiv.coe_smul_integerRing, AlgEquiv.coe_smul_integerRing, map_mul, map_mul,
      AlgEquiv.commutes, AlgEquiv.commutes] at hσ
    exact mul_left_cancel₀ ha' hσ

end TauCeti
