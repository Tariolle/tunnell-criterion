/-
Copyright (c) 2020 Thomas Browning, Patrick Lutz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning, Patrick Lutz, Yongle Hu, Jingting Wang

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.SeparableClosure
public import Backport.Patch.Mathlib.Algebra.Algebra.Hom
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.Algebra.Order.Hom.MonoidWithZero
public import Backport.Patch.Mathlib.Algebra.Polynomial.Basic
public import Backport.Patch.Mathlib.Algebra.Polynomial.Coeff
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.Operations
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Algebra.Ring.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Defs
public import Backport.Patch.Mathlib.Algebra.Squarefree.Basic
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.FieldTheory.SeparableClosure
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.Constructions
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.LinearAlgebra.Prod
public import Backport.Patch.Mathlib.LinearAlgebra.TensorProduct.Tower
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic

/- Declarations of `Mathlib.FieldTheory.Galois.Basic` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Galois Extensions

In this file we define Galois extensions as extensions which are both separable and normal.

## Main definitions

- `IsGalois F E` where `E` is an extension of `F`
- `fixedField H` where `H : Subgroup Gal(E/F)`
- `fixingSubgroup K` where `K : IntermediateField F E`
- `intermediateFieldEquivSubgroup` where `E/F` is finite dimensional and Galois

## Main results

- `IntermediateField.fixingSubgroup_fixedField` : If `E/F` is finite dimensional (but not
  necessarily Galois) then `fixingSubgroup (fixedField H) = H`
- `IsGalois.fixedField_fixingSubgroup`: If `E/F` is finite dimensional and Galois
  then `fixedField (fixingSubgroup K) = K`

Together, these two results prove the Galois correspondence.

- `IsGalois.tfae` : Equivalent characterizations of a Galois extension of finite degree

## Additional results

- Instances for `Algebra.IsQuadraticExtension`: a quadratic extension is Galois (if separable)
  with cyclic and thus abelian Galois group.
-/

@[expose] public section

open scoped Polynomial IntermediateField

open Module AlgEquiv IntermediateField

section

variable (F : Type*) [Field F] (E : Type*) [Field E] [Algebra F E]

variable {F E}

-- see Note [lower instance priority]
variable (F E)

namespace IsGalois

variable {E}

variable (E)

end IsGalois

end

section IsGaloisTower

variable (F K E : Type*) [Field F] [Field K] [Field E] {E' : Type*} [Field E'] [Algebra F E']
variable [Algebra F K] [Algebra F E] [Algebra K E] [IsScalarTower F K E]

variable {F E}

-- see Note [lower instance priority]

end IsGaloisTower

section GaloisCorrespondence

variable {F : Type*} [Field F] {E : Type*} [Field E] [Algebra F E]
variable (H : Subgroup Gal(E/F)) (K : IntermediateField F E)

namespace IntermediateField

theorem le_fixedField_iff_le_fixingSubgroup : K ≤ fixedField H ↔ H ≤ fixingSubgroup K :=
  ⟨fun h g hg x => h (Subtype.mem x) ⟨g, hg⟩, fun h x hx g => h (Subtype.mem g) ⟨x, hx⟩⟩

@[simp]
theorem coe_fixingSubgroupEquiv_apply (σ : K.fixingSubgroup) :
    ⇑(K.fixingSubgroupEquiv σ) = ⇑σ.val :=
  rfl

@[simp]
theorem coe_fixingSubgroupEquiv_symm_apply (σ : Gal(E/K)) :
    ⇑(K.fixingSubgroupEquiv.symm σ).val = ⇑σ :=
  rfl

@[simp]
theorem coe_subgroupEquivAlgEquiv_apply [FiniteDimensional F E] (σ : H) :
    ⇑(subgroupEquivAlgEquiv H σ) = ⇑σ.val :=
  rfl

@[simp]
theorem coe_subgroupEquivAlgEquiv_symm_apply [FiniteDimensional F E] (σ : Gal(E/fixedField H)) :
    ⇑((subgroupEquivAlgEquiv H).symm σ).val = ⇑σ :=
  rfl

end IntermediateField

namespace IsGalois

section
variable [FiniteDimensional F E] [IsGalois F E]

end

end IsGalois

section

/-In this section we prove that the normal subgroups correspond to the Galois subextensions
in the Galois correspondence and its related results. -/

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

open IntermediateField

open scoped Pointwise
-- #count_heartbeats in

namespace IsGalois

variable (E : IntermediateField K L)

open scoped Pointwise

end IsGalois

end

end GaloisCorrespondence

section GaloisEquivalentDefinitions

variable (F : Type*) [Field F] (E : Type*) [Field E] [Algebra F E]

namespace IsGalois

variable {F} {E}
variable {p : F[X]}

end IsGalois

end GaloisEquivalentDefinitions

section normalClosure

variable (k K F : Type*) [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F] [Algebra K F]
  [IsScalarTower k K F]

/-- Let $F / K / k$ be a tower of field extensions. If $K$ is separable over $k$ and $F$ is normal
over $k$, then the normal closure of $K$ over $k$ in $F$ is Galois over $k$. -/
instance IsGalois.normalClosure_of_isSeparable [Algebra.IsSeparable k K] [Normal k F] :
    IsGalois k (IntermediateField.normalClosure k K F) where -- port: d13f23b7 name; `IsGalois.normalClosure` would shadow it
  -- port: d13f23b7 does not fill instance fields from instances in scope
  to_isSeparable := by
    simp_rw [← le_separableClosure_iff, normalClosure_le_iff, le_separableClosure_iff]
    exact fun f ↦ AlgEquiv.Algebra.isSeparable f.equivFieldRange
  to_normal := inferInstance

variable [IsGalois k F]

end normalClosure


section restrictRestrictAlgEquivMapHom

namespace IntermediateField

variable {F E : Type*} (E' : Type*) [Field F] [Field E] [Field E']
  [Algebra F E] [Algebra F E'] [Algebra E E'] [IsScalarTower F E E']
  (K L : IntermediateField F E) [Normal F K]

end IntermediateField

end restrictRestrictAlgEquivMapHom

section Compositum

variable {F : Type*} [Field F]

namespace IntermediateField

variable {E : Type*} [Field E] [Algebra F E]

end IntermediateField

end Compositum

namespace Algebra

variable (F K : Type*) [Field F] [Field K] [Algebra F K] [IsQuadraticExtension F K]

end Algebra
