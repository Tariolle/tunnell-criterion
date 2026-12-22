/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import Mathlib.Algebra.Module.PUnit
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.Pointwise
import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Complements to Mathlib's Galois correspondence: its interaction with the complete-lattice
operations, when a fixed field and an intermediate field generate the whole extension, when the
correspondence survives dropping finiteness of `M / K` for a finite subgroup, and what the
correspondence gives for a cyclic subgroup.

Taking fixed fields always sends joins of automorphism subgroups to intersections of intermediate
fields. For two finite subgroups it also sends their intersection to the compositum of their
fixed fields, with no hypothesis on the ambient extension. The indexed intersection law is stated
for finite Galois extensions, including the empty family. Both binary and indexed forms are recorded
so that finite generating families and arbitrary families can use these lattice laws without
manually passing through the order dual in the Galois correspondence.

For a finite subgroup `H ≤ Gal(M/K)` and an intermediate field `E`, the fixed field of `H` and
`E` generate `M` exactly when `H` meets the fixers of `E` trivially.
With no hypothesis on `M / K`, the fixers of an arbitrary join of intermediate fields are the
automorphisms fixing each of them.

The correspondence is equivariant for conjugation: the fixed field of a conjugate subgroup is the
image of the fixed field under the conjugating automorphism. Hence, over a normal extension, a
normal subgroup fixes a normal subextension.

The correspondence between subgroups and their fixed fields also holds with no hypothesis on
`M / K` at all, provided the subgroup is finite: Artin's theorem makes `M` finite Galois over the
fixed field of a finite `H`, and the fixers of that field are then exactly `H`. This is how a
subgroup of the automorphism group of an infinite extension is recovered from the field it cuts
out; the fixing subgroup of a subfield over which `M` is finite is finite for the same reason.

The last results specialise the correspondence to a *cyclic* subgroup: the field fixed by a finite
cyclic group of automorphisms has `M` cyclic over it, and for `⟨σ⟩` there is a named automorphism
over the fixed field — `AlgEquiv.toFixedFieldAlgEquiv σ` acts on `M` as `σ` does, and generates
once `⟨σ⟩` is finite.

Neither `M / K` Galois nor `M / K` finite is needed, and neither is faithfulness of the action:
`FixedPoints.toAlgAut_surjective` asks only that the group be finite, and cyclicity passes along
its surjection. The fixed-point subfield it produces is the one underlying
`IntermediateField.fixedField`. Finiteness of the group alone also makes `M` algebraic over any
`K` over which the fixed field is purely inseparable.

A simple extension `K⟮x⟯` is fixed pointwise by exactly those automorphisms that fix `x`, so
its fixing subgroup is the stabilizer of `x`; this too needs no hypothesis on `M / K` at all.

Two facts hold for every intermediate field `E` algebraic over `K`, with no separability anywhere
and nothing asked of `M / K`: its fixing subgroup is closed in the Krull topology, being the
intersection over the finite simple subextensions of their open fixing subgroups; and it is
unchanged by cutting `E` down to its part inside `separableClosure K M`, because every element of
`E` has a `q`-th power iterate there. The second is why a Galois correspondence over an
inseparable extension can only be indexed by the intermediate fields of the separable closure.
Closedness of fixing subgroups also means that a subgroup and its closure
cut out the same field, so over a Galois `M / K` the fixers of the field fixed by `H` are exactly
the closure of `H`.

* `Subgroup.fixedField_inf` and `Subgroup.fixedField_sup`
* `Subgroup.fixedField_iInf` and `Subgroup.fixedField_iSup`
* `Subgroup.fixedField_sup_eq_top_iff`
* `Subgroup.fixedField_map_conj`
* `IntermediateField.normal_fixedField`: the fixed field of a normal subgroup is normal, over a
  normal extension of any degree
* `IntermediateField.fixingSubgroup_inf`
* `IntermediateField.fixingSubgroup_iSup`
* `IntermediateField.fixingSubgroup_isClosed_of_isAlgebraic`
* `IntermediateField.fixedField_topologicalClosure` and
  `IntermediateField.fixingSubgroup_fixedField_eq_topologicalClosure`: a subgroup and its Krull
  closure have the same fixed field, whose fixers are that closure when `M / K` is Galois
* `IntermediateField.fixingSubgroup_inf_separableClosure`
* `IntermediateField.fixedField_fixingSubgroup`: the correspondence over an intermediate field
  with Galois extension above it, without a Galois assumption on the original base
* `InfiniteGalois.fixingSubgroup_injective`: in a Galois extension, possibly infinite, an
  intermediate field is determined by its fixing subgroup.
* `IntermediateField.fixingSubgroup_fixedField_of_finite`
* `IntermediateField.finiteDimensional_fixedField` and `IntermediateField.isGalois_fixedField`:
  Artin's theorem on the fixed field of a finite subgroup, with no hypothesis on `M / K`
* `IntermediateField.finite_of_finiteDimensional_fixedField`
* `IntermediateField.fixedField_le_iff_fixingSubgroup_le_of_isClosed` and
  `IntermediateField.finiteDimensional_fixedField_of_isOpen`: the infinite Galois correspondence
  for a closed subgroup, and finiteness of the field fixed by an open one
* `IntermediateField.fixingSubgroup_fixedField_of_isOpen`,
  `IntermediateField.finrank_fixedField_of_isOpen` and
  `IntermediateField.finrank_fixedField_stabilizer_of_isOpen`: an open subgroup is the fixing
  subgroup of its fixed field, whose degree is the index, or the orbit size for a stabilizer
* `IntermediateField.card_fixingSubgroup_le`
* `IntermediateField.fixingSubgroup_adjoin_simple`, with
  `IntermediateField.mem_fixedField_stabilizer`,
  `IntermediateField.fixedField_stabilizer_eq_adjoin_simple`,
  `IntermediateField.fixedField_iInf_stabilizer_eq_adjoin_range` and
  `IntermediateField.adjoin_eq_top_of_fixedField_stabilizer`: the stabilizer of `x` fixes
  exactly `K⟮x⟯`, in which `x` is a primitive element
* `IntermediateField.apply_eq_apply_of_smul_eq_smul`: automorphisms with the same effect on a
  point of a Galois set agree on the field fixed by its stabilizer
* `IntermediateField.apply_eq_self_of_forall_mem_inf`: inside an extension `Ω / L`, an automorphism
  fixing `E ∩ F` fixes `F`, for `E` finite normal over a smaller base, `F ≤ L(E)` and `Ω / F`
  Galois
* `FixedPoints.isCyclic_algEquiv`
* `Algebra.IsAlgebraic.of_fixedPoints_le_perfectClosure`: a field is algebraic over `K` when the
  fixed field of a finite group acting on it is purely inseparable over `K`
* `AlgEquiv.toFixedFieldAlgEquiv`, with `AlgEquiv.zpowers_toFixedFieldAlgEquiv_eq_top` and
  `AlgEquiv.card_algEquiv_fixedField_zpowers`
* `AlgEquiv.fixedField_zpowers_mul_comm` and `AlgEquiv.restrictScalars_mem_zpowers`: the
  automorphisms over a finite cyclic fixed field commute and restrict to powers of its generator
* `TauCeti.natCard_algEquiv_dvd_finrank`: the automorphism group of a finite extension has order
  dividing the degree, since that order is the degree over the field fixed by all automorphisms
* `IntermediateField.fixedField_stabilizer_smul`: translating a point along an
  `M ≃ₐ[K] M`-action maps its stabilizer's fixed field by the translating automorphism
* `TauCeti.fixedFieldStabilizerSmulEquiv` and `TauCeti.apply_fixedField_stabilizer_out`, with
  `TauCeti.finrank_fixedField_stabilizer_smul` and `TauCeti.finrank_fixedField_stabilizer_out`:
  translating a point conjugates its stabilizer, giving isomorphic fixed fields across an orbit
* `TauCeti.apply_fixedField_stabilizer_smul` and
  `TauCeti.apply_fixedField_stabilizer_out_of_injective`: every `K`-algebra isomorphism invariant
  of intermediate fields is constant along orbits and along equivariant injections
-/

public section

open IntermediateField

namespace IntermediateField

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

/-- The Galois connection between fixing subgroups and fixed intermediate fields. -/
theorem fixingSubgroup_fixedField_gc :
    GaloisConnection
      (OrderDual.toDual ∘
        (fixingSubgroup : IntermediateField K M → Subgroup (M ≃ₐ[K] M)))
      ((fixedField : Subgroup (M ≃ₐ[K] M) → IntermediateField K M) ∘
        OrderDual.ofDual) :=
  fun E H ↦ (le_fixedField_iff_le_fixingSubgroup H.ofDual E).symm

/-- **Artin's theorem**: `M` is finite over the field fixed by a finite group of automorphisms.

Mathlib has this for `FixedPoints.subfield H M`; the fixed field of the Galois correspondence is
the same subfield, and this is the instance on that form, with no hypothesis on `M / K`. -/
instance finiteDimensional_fixedField (H : Subgroup (M ≃ₐ[K] M)) [Finite H] :
    FiniteDimensional (fixedField H) M :=
  have := Fintype.ofFinite H
  inferInstanceAs (FiniteDimensional (FixedPoints.subfield H M) M)

/-- **Artin's theorem**: `M` is Galois over the field fixed by a finite group of automorphisms,
Mathlib's `IsGalois.of_fixed_field` on the fixed field of the Galois correspondence. -/
instance isGalois_fixedField (H : Subgroup (M ≃ₐ[K] M)) [Finite H] :
    IsGalois (fixedField H) M :=
  IsGalois.of_fixed_field M H

/-- **An open subgroup is recovered from its fixed field**, for a Galois extension `M / K` of any
degree: an open subgroup is closed for the Krull topology, and Mathlib's
`InfiniteGalois.fixingSubgroup_fixedField` recovers closed subgroups. -/
theorem fixingSubgroup_fixedField_of_isOpen [IsGalois K M]
    {H : Subgroup (M ≃ₐ[K] M)} (hH : IsOpen (H : Set (M ≃ₐ[K] M))) :
    (fixedField H).fixingSubgroup = H :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨H, Subgroup.isClosed_of_isOpen H hH⟩

/-- **The fixed field of an open subgroup is finite** over the base, for a Galois extension
`M / K` of any degree: the open subgroup is the fixing subgroup of its fixed field, and Mathlib's
`InfiniteGalois.isOpen_iff_finite` identifies the intermediate fields with open fixers. -/
theorem finiteDimensional_fixedField_of_isOpen [IsGalois K M]
    {H : Subgroup (M ≃ₐ[K] M)} (hH : IsOpen (H : Set (M ≃ₐ[K] M))) :
    FiniteDimensional K (fixedField H) := by
  rw [← InfiniteGalois.isOpen_iff_finite, fixingSubgroup_fixedField_of_isOpen hH]
  exact hH

end IntermediateField

namespace InfiniteGalois

end InfiniteGalois

namespace Subgroup

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

end Subgroup

namespace IntermediateField

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

/-- **The fixing subgroup of a join of fields is the meet of the fixing subgroups.** An
automorphism fixes `⨆ i, E i` pointwise exactly when it fixes every `E i` pointwise. This is the
indexed form of Mathlib's `IntermediateField.fixingSubgroup_sup`, and like it needs no hypothesis
on `M / K`. -/
theorem fixingSubgroup_iSup {ι : Sort*} (E : ι → IntermediateField K M) :
    (⨆ i, E i).fixingSubgroup = ⨅ i, (E i).fixingSubgroup :=
  congrArg OrderDual.ofDual (fixingSubgroup_fixedField_gc (K := K) (M := M)).l_iSup

/-- **A fixing subgroup sees only the separable closure.** For an intermediate field `E` algebraic
over `K` a `K`-automorphism of `M` fixing `E ⊓ separableClosure K M` pointwise already fixes `E`
pointwise, because every `x ∈ E` has a power `x ^ q ^ n` in that intersection, `q` the exponential
characteristic of `K`.

So an intermediate field outside the separable closure is invisible to the correspondence between
fixing subgroups and fields: it has the same fixing subgroup as its separable part. Like
`IntermediateField.fixingSubgroup_isClosed_of_isAlgebraic` this asks nothing of `M / K`; the power
is produced inside `E`, where `separableClosure K E` is what the elements of `E` are purely
inseparable over. -/
theorem fixingSubgroup_inf_separableClosure (E : IntermediateField K M)
    [Algebra.IsAlgebraic K E] :
    (E ⊓ separableClosure K M).fixingSubgroup = E.fixingSubgroup := by
  have hM : ExpChar M (ringExpChar K) :=
    expChar_of_injective_algebraMap (algebraMap K M).injective _
  have hS : ExpChar (separableClosure K E) (ringExpChar K) :=
    expChar_of_injective_algebraMap (algebraMap K (separableClosure K E)).injective _
  refine le_antisymm (fun σ hσ ↦ ?_) (fixingSubgroup_antitone inf_le_left)
  rw [mem_fixingSubgroup_iff] at hσ ⊢
  intro x hx
  obtain ⟨n, y, hy⟩ :=
    IsPurelyInseparable.pow_mem (separableClosure K E) (ringExpChar K) (⟨x, hx⟩ : E)
  have hyM : ((y : E) : M) = x ^ ringExpChar K ^ n := by
    simpa using congrArg (algebraMap E M) hy
  have hyS : x ^ ringExpChar K ^ n ∈ separableClosure K M := by
    rw [← hyM]
    exact (map_mem_separableClosure_iff (IsScalarTower.toAlgHom K E M)).mpr y.property
  have hpow : σ x ^ ringExpChar K ^ n = x ^ ringExpChar K ^ n := by
    rw [← map_pow]
    exact hσ _ (mem_inf.mpr ⟨_root_.pow_mem hx _, hyS⟩)
  exact iterateFrobenius_inj M (ringExpChar K) n hpow

/-- **An intermediate field over which `M` is finite has a finite fixing subgroup**, being a copy
of the automorphism group of the finite extension `M / E`. -/
instance finite_fixingSubgroup (E : IntermediateField K M) [FiniteDimensional E M] :
    Finite (fixingSubgroup E) :=
  .of_equiv _ (fixingSubgroupEquiv E).symm.toEquiv

/-- **A group of automorphisms whose fixed field has finite codegree is finite.** Thus a subgroup
of `K`-automorphisms cannot be infinite when `M` is finite over its fixed field. -/
theorem finite_of_finiteDimensional_fixedField (H : Subgroup (M ≃ₐ[K] M))
    [FiniteDimensional (fixedField H) M] : Finite H :=
  letI := finite_fixingSubgroup (fixedField H)
  have hH : H ≤ fixingSubgroup (fixedField H) := (le_fixedField_iff_le_fixingSubgroup _ _).mp le_rfl
  .of_injective (Set.inclusion hH) (Set.inclusion_injective hH)

-- The subgroup extensionality argument below, reducing membership of `K⟮x⟯.fixingSubgroup` to
-- `IntermediateField.forall_mem_adjoin_smul_eq_self_iff` at the singleton `{x}`, is adapted from
-- the proof of `stabilizer_isOpen_of_isIntegral` in `Mathlib/FieldTheory/KrullTopology.lean`,
-- which uses it there to identify a point stabilizer with the fixing subgroup of a finite
-- intermediate field. Here it is recorded as a statement in its own right, with no integrality
-- hypothesis.

section Restriction

variable {k L Ω : Type*} [Field k] [Field L] [Field Ω] [Algebra k L] [Algebra k Ω]
  [Algebra L Ω] [IsScalarTower k L Ω]

end Restriction

end IntermediateField

namespace Subgroup

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

end Subgroup

namespace IntermediateField

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

/-- **The fixed field of a normal subgroup is normal** over `K`, for a normal extension `M / K`
of any degree, separable or not: for `τ ∈ H` and `σ ∈ Gal(M/K)` also `σ⁻¹ τ σ ∈ H`, so `σ` maps
`fixedField H` into itself. Mathlib's `IsGalois.of_fixedField_normal_subgroup` is the case of a
Galois extension `M / K`, where the fixed field is moreover separable. -/
instance normal_fixedField [Normal K M] (H : Subgroup (M ≃ₐ[K] M)) [hH : H.Normal] :
    Normal K (fixedField H) :=
  normal_iff_forall_map_le'.mpr <| by
    rintro σ _ ⟨x, hx, rfl⟩ τ
    exact (AlgEquiv.symm_apply_eq σ).mp (hx ⟨σ⁻¹ * τ * σ, hH.conj_mem' τ.val τ.property σ⟩)

end IntermediateField

namespace FixedPoints

end FixedPoints

namespace Algebra.IsAlgebraic

end Algebra.IsAlgebraic

namespace AlgEquiv

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

end AlgEquiv

namespace TauCeti

end TauCeti
