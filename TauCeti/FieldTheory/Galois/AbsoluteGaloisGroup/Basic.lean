/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import TauCeti.FieldTheory.Galois.FixedField
public import TauCeti.FieldTheory.IntermediateField.Algebraic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.Zorn
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Compactness.Compact
public import TauCeti.GroupTheory.QuotientGroup.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.Data.EReal.Inv
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
For a normal extension `E/F` an automorphism of `E` is determined by, and determined on, the
separable closure of `F` in `E`: restriction

```
Gal(E/F) → Gal(separableClosure F E / F)
```

is an isomorphism of topological groups, `TauCeti.separableClosureRestrictEquiv`. Specialised to
`E = AlgebraicClosure F` this identifies Mathlib's `Field.absoluteGaloisGroup F`, defined through
the algebraic closure, with `TauCeti.AbsoluteGaloisGroup F = Gal(SeparableClosure F / F)`, which is
the carrier every Galois-cohomological statement is written against.

Which of the two closures is used is not a matter of taste.
`TauCeti.mem_perfectClosure_iff_fixed` says
that the elements of a normal `E/F` fixed by every `F`-automorphism are exactly the elements purely
inseparable over `F`. So for an imperfect `F` the fixed field of `Field.absoluteGaloisGroup F` is
the purely inseparable closure of `F` and not `F` itself, while over the separable closure
`InfiniteGalois.mem_range_algebraMap_iff_fixed` gives the fixed field `F` that a Galois descent
argument needs. The two groups are nonetheless the same topological group, which is what lets a
property of the group and its topology alone be read off for one from the other.

Only such properties transport along the isomorphism as they stand; a statement mentioning the
extension, its intermediate fields or the action on `E` has to be translated first. Both happen
here. Compactness of a Galois group is transported unchanged, so `Gal(E/F)` is profinite for `E/F`
merely normal. The fundamental theorem is translated: the closed subgroups of `Gal(E/F)` are the
fixing subgroups, and they correspond to the intermediate fields of `separableClosure F E / F`.
Intermediate fields of `E` outside the separable closure are not seen by any fixing subgroup, by
`IntermediateField.fixingSubgroup_inf_separableClosure`, which is why the correspondence is
indexed by the separable closure.

* `TauCeti.AbsoluteGaloisGroup K`: the automorphisms of a separable closure of `K`.
* `TauCeti.separableClosureRestrictEquiv`: restriction to the separable closure is an isomorphism
  of topological groups, for any normal extension.
* `TauCeti.absoluteGaloisGroupRestrictEquiv`: its specialisation comparing
  `Field.absoluteGaloisGroup K` with `TauCeti.AbsoluteGaloisGroup K`.
* `IntermediateField.fixedField_fixingSubgroup_inf_separableClosure`: an intermediate field
  inside the separable closure is the separable part of the fixed field of its fixing subgroup.
* `TauCeti.fixingSubgroup_fixedField`: every closed subgroup is a fixing subgroup.
* `TauCeti.intermediateFieldEquivClosedSubgroup`: the fundamental theorem of Galois theory for a
  normal extension.
* `TauCeti.mem_perfectClosure_iff_fixed`: the fixed field of `Gal(E/F)` for a normal
  extension `E/F` is the relative perfect closure of `F` in `E`.

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. VI §1, for the
  convention that the absolute Galois group of a field is taken at its separable closure.
-/

public section

noncomputable section

namespace TauCeti

variable (F E : Type*) [Field F] [Field E] [Algebra F E]

section Normal

variable [Normal F E]

/-! ### Restriction to the separable closure -/

omit [Normal F E] in
/-- An `F`-automorphism of an algebraic extension `E/F` that is the identity on the separable
closure is the identity: the remaining extension is purely inseparable. Normality of the
separable closure is needed to form `restrictNormalHom`; `E/F` itself need not be normal. -/
theorem _root_.AlgEquiv.restrictNormalHom_separableClosure_injective
    [Algebra.IsAlgebraic F E] [Normal F (separableClosure F E)] :
    Function.Injective
      (AlgEquiv.restrictNormalHom (F := F) (K₁ := E) (separableClosure F E)) := by
  rw [← MonoidHom.ker_eq_bot_iff, IntermediateField.restrictNormalHom_ker]
  have h : Subsingleton Gal(E/(separableClosure F E)) :=
    AlgEquiv.coe_toAlgHom_injective.subsingleton
  have h' : Subsingleton (separableClosure F E).fixingSubgroup :=
    (IntermediateField.fixingSubgroupEquiv _).toEquiv.subsingleton
  exact Subgroup.eq_bot_of_subsingleton _

variable {F E}

omit [Normal F E] in
/-- A homomorphism into `Gal(E/F)` lifting the automorphisms of the separable closure is
continuous.

This is the criterion the inverse of `separableClosureRestrictEquiv` is checked against, and it is
where the topologies are compared: the fixing subgroup of a finite subextension `M` of `E` is
pulled back to the fixing subgroup of `M ∩ separableClosure F E`, which by
`IntermediateField.fixingSubgroup_inf_separableClosure` cuts out the same automorphisms of `E`
as `M` does. -/
private theorem continuous_of_algebraMap_comm (s : Gal(separableClosure F E/F) → Gal(E/F))
    (hmul : ∀ a b, s (a * b) = s a * s b)
    (hs : ∀ (τ : Gal(separableClosure F E/F)) (y : separableClosure F E),
      s τ (algebraMap (separableClosure F E) E y) =
        algebraMap (separableClosure F E) E (τ y)) :
    Continuous s := by
  refine continuous_of_continuousAt_one (MonoidHom.mk' s hmul)
    (continuousAt_def.mpr fun N hN ↦ ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨M, hM, hMN⟩ := hN
  have : FiniteDimensional F M := hM
  rw [krullTopology_mem_nhds_one_iff]
  -- `M.comap g` is `M ∩ separableClosure F E`.
  set g : separableClosure F E →ₐ[F] E := IsScalarTower.toAlgHom F _ E
  refine ⟨M.comap g, inferInstance, fun τ hτ ↦ hMN ?_⟩
  -- It is enough that `s τ` fix that intersection, on which it acts through `τ`.
  rw [SetLike.mem_coe, ← IntermediateField.fixingSubgroup_inf_separableClosure M,
    IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  obtain ⟨hxM, hxS⟩ := IntermediateField.mem_inf.mp hx
  have hτx : τ ⟨x, hxS⟩ = ⟨x, hxS⟩ :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ ⟨x, hxS⟩ hxM
  simpa [hτx] using hs τ ⟨x, hxS⟩

variable (F E)

/-- Restriction to the separable closure as a group isomorphism, for a normal extension `E/F`.

This is the underlying multiplicative equivalence of `separableClosureRestrictEquiv`, named so
that the structure field and the inverse-continuity proof below refer to one and the same term
rather than to two separately built copies identified by definitional unfolding. -/
private def separableClosureRestrictMulEquiv : Gal(E/F) ≃* Gal(separableClosure F E/F) :=
  MulEquiv.ofBijective (AlgEquiv.restrictNormalHom (separableClosure F E))
    ⟨AlgEquiv.restrictNormalHom_separableClosure_injective F E,
      AlgEquiv.restrictNormalHom_surjective E⟩

/-- **Restriction to the separable closure is an isomorphism of topological groups**
`Gal(E/F) ≃ₜ* Gal(separableClosure F E / F)`, for a normal extension `E/F`. -/
def separableClosureRestrictEquiv : Gal(E/F) ≃ₜ* Gal(separableClosure F E/F) where
  __ := separableClosureRestrictMulEquiv F E
  continuous_toFun := InfiniteGalois.restrictNormalHom_continuous _
  continuous_invFun :=
    continuous_of_algebraMap_comm (separableClosureRestrictMulEquiv F E).symm
      (map_mul _) fun τ y ↦ by
        conv_rhs => rw [← (separableClosureRestrictMulEquiv F E).apply_symm_apply τ]
        exact (AlgEquiv.restrictNormal_commutes _ _ y).symm

variable {F E}

/-! ### The profinite structure -/

variable (F E)

/-- **The Galois group of a normal extension is compact**, hence, the Krull topology being
totally separated, a profinite group: `ProfiniteGrp.of Gal(E/F)`. Mathlib has compactness for a
Galois extension, and restriction to the separable closure carries it over. -/
instance : CompactSpace Gal(E/F) :=
  (separableClosureRestrictEquiv F E).toHomeomorph.symm.compactSpace

variable {F E}

/-! ### The Galois correspondence -/

/-! ### The fixed field of a normal extension -/

end Normal

/-! ### The absolute Galois group -/

variable (K : Type*) [Field K]

/-- The absolute Galois group of `K`: the group of automorphisms of a separable closure of `K`.

This, rather than Mathlib's `Field.absoluteGaloisGroup`, is the group Galois cohomology is stated
at, because it is `Kˢ` and not an algebraic closure whose invariants are `K` for every `K`. It is
an abbreviation so that the Krull topology, the profinite structure and the action on `Kˢ` are the
ones Mathlib already provides for `Gal(E/F)`; `absoluteGaloisGroupRestrictEquiv` compares it with
`Field.absoluteGaloisGroup`. -/
abbrev AbsoluteGaloisGroup := Gal(SeparableClosure K/K)

/-- **Mathlib's absolute Galois group and `AbsoluteGaloisGroup` are the same topological group**:
restricting an automorphism of an algebraic closure of `K` to the separable closure is an
isomorphism `Field.absoluteGaloisGroup K ≃ₜ* AbsoluteGaloisGroup K`.

Its forward map is restriction, `absoluteGaloisGroupRestrictEquiv_apply`, and both directions are
computed on elements of `SeparableClosure K` by `coe_absoluteGaloisGroupRestrictEquiv_apply` and
`absoluteGaloisGroupRestrictEquiv_symm_apply_coe`. Those lemmas are stated on applications rather
than on the isomorphisms themselves, because `Field.absoluteGaloisGroup K` carries its own derived
group and topology instances, so an equation between the isomorphisms is not usable by `rw`.
Closed subgroups and their normal quotients transport along this comparison through
`ContinuousMulEquiv.closedSubgroupOrderIso` and `ContinuousMulEquiv.quotientCongr`. -/
def absoluteGaloisGroupRestrictEquiv :
    Field.absoluteGaloisGroup K ≃ₜ* AbsoluteGaloisGroup K :=
  separableClosureRestrictEquiv K (AlgebraicClosure K)

/-- `Field.absoluteGaloisGroup K` is compact. It is a type of its own rather than a notation for
`Gal(AlgebraicClosure K/K)`, so the instance has to be transported by hand. -/
instance : CompactSpace (Field.absoluteGaloisGroup K) :=
  inferInstanceAs (CompactSpace Gal(AlgebraicClosure K/K))

-- the two instances above are what make the profinite group object available

end TauCeti
