/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.Algebra.GroupAction.AlgHom
public import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.GroupTheory.Coset.Basic
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic


/-!
For fields `L` and `M` over a base `F`, the group `M ≃ₐ[F] M` acts on the embeddings
`L →ₐ[F] M` by postcomposition (`TauCeti/Algebra/GroupAction/AlgHom.lean`). This file records
the facts that make that action a dictionary for the subfields of `L`.

*Stabilizers.* The automorphisms fixing an embedding `φ` are exactly those fixing its image
`φ(L)` pointwise. Together with transitivity this identifies the coset space of
`Gal(M / φ(L))` with the set of all embeddings, the coset of `g` corresponding to `g ∘ φ`.

*Transitivity.* When `M / F` is normal, any two embeddings lie in the same orbit, because an
isomorphism between two embedded images extends to `M`. This asserts nothing about existence:
if no embedding `L →ₐ[F] M` exists the statement holds vacuously.

*Faithfulness.* When the embedded images generate `M` — that is, when
`IntermediateField.normalClosure F L M = ⊤` — an automorphism fixing every embedding is the
identity, so the action has trivial kernel.

*Counting.* When `L / F` is finite and separable, `M / F` is normal, and at least one embedding
`L →ₐ[F] M` exists, there are exactly `[L : F]` of them. All three hypotheses are needed: without
separability the count drops, and without normality the minimal polynomials need not split in `M`.

*Orbit maps.* If the subgroup fixing an intermediate field `K` fixes a point `x` of any
`Gal(M / F)`-set, an embedding of `K` into a normal `M` determines a point in the orbit of `x`.
This gives the surjection `G / Gal(M / K) → G / Stab(x)`, with fibres of cardinality
`[Stab(x) : Gal(M / K)]`. When `K / F` is separable, its degree is the orbit cardinality times
this relative index, so every finite separable field of definition bounds the orbit size.
The construction combines `fixingSubgroupQuotientEquivAlgHom` with Mathlib's
`MulAction.orbitEquivQuotientStabilizer` to identify embeddings and orbit points with cosets.

* `AlgHom.liftNormal_equivFieldRange_apply`: lifting the isomorphism between two embedded
  images carries one embedding to the other. This isolates the field-range bookkeeping.
* `AlgEquiv.isPretransitiveAlgHom`: over a normal `M / F`, any two embeddings lie in one orbit.
* `TauCeti.FieldTheory.stabilizer_algHom_eq_fixingSubgroup`: the stabilizer of an embedding `φ`
  is the subgroup fixing `φ(L)`.
* `AlgHom.fixingSubgroup_fieldRange_conj`: the fixing subgroups of two embedded
  images are conjugate in a normal ambient extension.
* `TauCeti.FieldTheory.fixingSubgroupQuotientEquivAlgHom`: over a normal `M / F`, the cosets of
  that subgroup are the embeddings of `L` into `M`.
* `TauCeti.FieldTheory.eq_one_of_forall_smul_eq`: if the embedded images generate `M`, an
  automorphism fixing every embedding is the identity.
* `TauCeti.FieldTheory.faithfulSMul_of_normalClosure_eq_top`: equivalently, the action is
  faithful. Injectivity of the permutation representation is then Mathlib's
  `smul_left_injective'`.
* `TauCeti.FieldTheory.embeddingToOrbit`: embeddings of a field whose fixing subgroup fixes a point
  surject onto that point's orbit, with equivariance and a characteristic restriction equation.
* `TauCeti.FieldTheory.card_fiber_embeddingToOrbit`: each fibre has cardinality the relative
  index of the fixing subgroup in the stabilizer.
* `TauCeti.FieldTheory.finrank_eq_card_orbit_mul_relIndex`: for separable `K / F` in a normal
  ambient extension the field degree is the orbit cardinality times that relative index.
* `AlgHom.card_of_normal`: for `L / F` finite separable and `M / F` normal admitting an embedding
  of `L`, there are exactly `[L : F]` embeddings.

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §2 and §9.
-/

public section

open Polynomial IntermediateField

namespace AlgHom

variable {F L M : Type*} [Field F] [Field L] [Field M] [Algebra F L] [Algebra F M]

/-- **Lifting the isomorphism between two embedded images carries one embedding to the other.**

This isolates the field-range and coercion bookkeeping: `φ x` is transported into `φ.fieldRange`,
the isomorphism `φ.fieldRange ≃ ψ.fieldRange` is applied there, and `liftNormal_commutes` brings
the result back to `M`. Keeping it separate lets `isPretransitiveAlgHom` state only the
mathematical step. -/
@[simp]
theorem liftNormal_equivFieldRange_apply [Normal F M] (φ ψ : L →ₐ[F] M) (x : L) :
    ((φ.equivFieldRange.symm.trans ψ.equivFieldRange).liftNormal M) (φ x) = ψ x := by
  simpa using
    (AlgEquiv.liftNormal_commutes (φ.equivFieldRange.symm.trans ψ.equivFieldRange) M
      (φ.equivFieldRange x))

end AlgHom

namespace AlgEquiv

variable {F L M : Type*} [Field F] [Field L] [Field M] [Algebra F L] [Algebra F M]

/-- **Any two embeddings into a normal extension are conjugate**, so they lie in the same orbit.
No embedding is asserted to exist: when `L →ₐ[F] M` is empty this holds vacuously. -/
instance isPretransitiveAlgHom [Normal F M] :
    MulAction.IsPretransitive (M ≃ₐ[F] M) (L →ₐ[F] M) where
  -- Transport `φ`'s field range onto `ψ`'s, then lift that isomorphism to `M` by normality.
  exists_smul_eq φ ψ :=
    ⟨(φ.equivFieldRange.symm.trans ψ.equivFieldRange).liftNormal M, AlgHom.ext fun x => by
      rw [AlgEquiv.smul_algHom_apply]
      exact AlgHom.liftNormal_equivFieldRange_apply φ ψ x⟩

end AlgEquiv

namespace TauCeti.FieldTheory

variable {F L M : Type*} [Field F] [Field L] [Field M] [Algebra F L] [Algebra F M]

/-- **The stabilizer of an embedding is the subgroup fixing its image**: an automorphism of `M`
fixes `φ` under postcomposition exactly when it fixes `φ(L)` pointwise. No hypothesis on `M / F`
is needed. -/
theorem stabilizer_algHom_eq_fixingSubgroup (φ : L →ₐ[F] M) :
    MulAction.stabilizer (M ≃ₐ[F] M) φ = φ.fieldRange.fixingSubgroup := by
  ext g
  rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_algHom_eq_self_iff,
    IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h _ ⟨x, hx⟩ => hx ▸ h x, fun h x => h (φ x) ⟨x, rfl⟩⟩

end TauCeti.FieldTheory

namespace AlgHom

variable {F L M : Type*} [Field F] [Field L] [Field M] [Algebra F L] [Algebra F M]

end AlgHom

namespace TauCeti.FieldTheory

variable {F L M : Type*} [Field F] [Field L] [Field M] [Algebra F L] [Algebra F M]

/-- **The cosets of `Gal(M / φ(L))` are the embeddings of `L` into `M`** for a normal `M / F`,
the coset of `g` corresponding to `g ∘ φ`. -/
noncomputable def fixingSubgroupQuotientEquivAlgHom [Normal F M] (φ : L →ₐ[F] M) :
    (M ≃ₐ[F] M) ⧸ φ.fieldRange.fixingSubgroup ≃ (L →ₐ[F] M) :=
  (Subgroup.quotientEquivOfEq (stabilizer_algHom_eq_fixingSubgroup φ).symm).trans
    (TauCeti.quotientStabilizerEquiv (M ≃ₐ[F] M) φ)

/-- `fixingSubgroupQuotientEquivAlgHom` sends the coset of `g` to `g ∘ φ`. -/
@[simp]
theorem fixingSubgroupQuotientEquivAlgHom_mk [Normal F M] (φ : L →ₐ[F] M) (g : M ≃ₐ[F] M) :
    fixingSubgroupQuotientEquivAlgHom φ (QuotientGroup.mk g) = g.toAlgHom.comp φ := by
  rw [fixingSubgroupQuotientEquivAlgHom, Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk,
    TauCeti.quotientStabilizerEquiv_mk, AlgEquiv.smul_algHom_def]

section Orbit

variable {X : Type*} [MulAction (M ≃ₐ[F] M) X] {K : IntermediateField F M} {x : X}

end Orbit

end TauCeti.FieldTheory

namespace AlgHom

variable {F L M : Type*} [Field F] [Field L] [Field M] [Algebra F L] [Algebra F M]

end AlgHom

end
