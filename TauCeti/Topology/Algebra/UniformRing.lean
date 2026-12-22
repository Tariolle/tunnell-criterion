/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Topology.Algebra.UniformRing
public import Mathlib.Topology.Algebra.GroupCompletion
public import Mathlib.Topology.Algebra.Star
public import Mathlib.Topology.Algebra.UniformMulAction
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
Results about `UniformSpace.Completion` as a ring: extensionality for continuous ring
homomorphisms, comparison across equal uniformities, the identification of a complete
Hausdorff ring with its completion, and the ring and star structures on completions of nonunital
rings.

`UniformSpace.Completion.ringHom_ext_of_continuous` is `UniformSpace.Completion.ext` for ring
homomorphisms: two continuous ring homomorphisms out of `Completion R` that agree after composing
with the coercion from `R` are equal. `R` is a topological ring carrying a compatible uniform
additive-group structure, and nothing more: neither `CompleteSpace` nor `T0Space` is required, and
`R` need not be commutative. This extensionality principle lets consumers state uniqueness on
the base ring instead of on the completion.

`UniformSpace.Completion.completeRingEquivSelf`: for a complete Hausdorff topological ring
`S`, the extension of the identity is a ring isomorphism `UniformSpace.Completion S ≃+* S`.
Its underlying function is that of the uniform bijection `UniformCompletion.completeEquivSelf`,
and its inverse is the canonical map from `S` into its completion.

The rest of the self-equivalence material is read off that identification. The isomorphism
is uniformly continuous
because `UniformCompletion.completeEquivSelf` is a uniform equivalence, and its inverse is
uniformly continuous because it *is* the canonical map into the completion. Over a base ring
`R` acting by *uniformly continuous* scalar multiplication the same map is `R`-linear, giving
`UniformSpace.Completion.completeAlgEquivSelf`. Uniform continuity of the action is not a
convenience: it is what makes the completion an `R`-algebra in the first place, since that is
what `UniformSpace.Completion.algebra` requires.

Mathlib's `UniformSpace.Completion.ring` completes unital topological rings. Completions of
nonunital rings arise as soon as an algebra without unit is completed, for example the convolution
algebra of compactly supported functions on a noncompact group. Following Mathlib's construction
for rings, multiplication extends by continuity to the completion of any uniform space with a
multiplication, `UniformSpace.Completion.instMul`, and the inclusion is multiplicative when
multiplication is continuous, `UniformSpace.Completion.coe_mul'`. The axioms of a nonunital
topological ring, and compatibility with scalars, pass to the completion. For a ring with unit
the multiplication is Mathlib's.

The star operation on the completion of a uniform additive group, and its star monoid and star
module laws, are in `TauCeti.Topology.Algebra.Star.Completion`. For a nonunital topological ring
with continuous star, the star ring law passes to the completion as well.

`RingHom.completionCoe_comp_heq` compares the coercion for two *equal* uniformities on the same
ring: following a fixed map by the coercion gives heterogeneously equal composites. It uses `HEq`
because the completion types depend on their uniformities.

`TauCeti.completionRingHom_heq_of_uniformSpace_eq` transports the characterization of a continuous
ring homomorphism between completions across equal source and target uniformities. The completed
rings may be noncommutative, and the fixed source of their structure maps may be a nonassociative
semiring. `TauCeti.ringHom_flat_of_completion_heq` transports flatness across such a heterogeneous
equality of maps, and `TauCeti.ringHom_flat_of_heq_of_uniformSpace_eq` gives the same transport for
maps from a fixed commutative ring into completions.

* `UniformSpace.Completion.completeRingEquivSelf`: the ring isomorphism
  `UniformSpace.Completion S ≃+* S`.
* `UniformSpace.Completion.completeAlgEquivSelf`: the same map as an `R`-algebra equivalence,
  for a complete Hausdorff topological `R`-algebra `S` whose scalar multiplication by `R` is
  uniformly continuous (`UniformContinuousConstSMul R S`).
* `UniformSpace.Completion.mapAlgHom`: the `R`-algebra map of completions induced by a
  continuous `R`-algebra map.
* `UniformSpace.Completion.mapAlgEquiv`: the `R`-algebra isomorphism of completions induced by
  an `R`-algebra isomorphism that is continuous in both directions.

* `RingHom.completionCoe_comp_heq`: equal uniformities on the codomain give heterogeneously equal
  composites with the coercion into the completion.
* `TauCeti.completionRingHom_heq_of_uniformSpace_eq`: compares continuous ring homomorphisms
  between completions for equal source and target uniformities.
* `TauCeti.ringHom_flat_of_completion_heq` and
  `TauCeti.ringHom_flat_of_heq_of_uniformSpace_eq`: transport flatness across heterogeneous map
  equalities between completions, or from a fixed ring into completions.
* `UniformSpace.Completion.ringHom_ext_of_continuous`: two continuous ring homomorphisms out of
  a completion that agree on the image of the coercion are equal.
* `UniformSpace.Completion.continuous_mapRingEquiv` and
  `UniformSpace.Completion.continuous_mapRingEquiv_symm`: the isomorphism of completions induced
  by a topological ring isomorphism is continuous in both directions.
* `UniformSpace.Completion.mapAlgHom_coe` and `UniformSpace.Completion.continuous_mapAlgHom`:
  the algebra map of completions extends the given map and is continuous.
* `UniformSpace.Completion.mapAlgHom_id` and `UniformSpace.Completion.mapAlgHom_comp`:
  the lift of algebra maps to completions is functorial. The projection lemmas
  `UniformSpace.Completion.toRingHom_mapAlgHom` and `UniformSpace.Completion.toAlgHom_mapAlgEquiv`
  relate the lifts of ring maps, algebra maps and algebra isomorphisms.
* `UniformSpace.Completion.mapAlgEquiv_coe` and `UniformSpace.Completion.continuous_mapAlgEquiv`:
  the algebra isomorphism of completions extends the given isomorphism and is continuous.
* `UniformSpace.Completion.mapAlgEquiv_symm` and
  `UniformSpace.Completion.continuous_mapAlgEquiv_symm`: its inverse is the algebra isomorphism
  induced by the inverse, and is continuous.
* `UniformSpace.Completion.mapAlgEquiv_refl` and `UniformSpace.Completion.mapAlgEquiv_trans`:
  the lift to completions is functorial; `UniformSpace.Completion.toRingEquiv_mapAlgEquiv`
  identifies its underlying ring isomorphism with `UniformSpace.Completion.mapRingEquiv`.
* `UniformSpace.Completion.coe_completeRingEquivSelf` and
  `UniformSpace.Completion.coe_completeRingEquivSelf_symm`: the isomorphism is
  `UniformCompletion.completeEquivSelf` and its inverse is the coercion into the completion.
* `UniformSpace.Completion.instNonUnitalRing` and `UniformSpace.Completion.instStarRing`: the
  completion of a nonunital topological ring is a nonunital ring, and a star ring when the star
  operation is continuous.
* `UniformSpace.Completion.uniformContinuous_completeRingEquivSelf` and
  `UniformSpace.Completion.uniformContinuous_completeRingEquivSelf_symm`: both directions are
  uniformly continuous, hence continuous by `UniformContinuous.continuous`.
-/

public section

namespace UniformSpace.Completion

section Congr

end Congr

section Ext

variable {R : Type*} [Ring R] [UniformSpace R] [IsTopologicalRing R] [IsUniformAddGroup R]
  {B : Type*} [NonAssocSemiring B] [TopologicalSpace B] [T2Space B]

end Ext

section MapRingEquiv

variable {α β : Type*} [Ring α] [UniformSpace α] [IsTopologicalRing α] [IsUniformAddGroup α]
  [Ring β] [UniformSpace β] [IsTopologicalRing β] [IsUniformAddGroup β]

/-- The ring isomorphism of completions induced by a topological ring isomorphism is continuous:
its underlying map is `UniformSpace.Completion.map`. -/
@[fun_prop, continuity]
theorem continuous_mapRingEquiv (f : α ≃+* β) (hf : Continuous f) (hf' : Continuous f.symm) :
    Continuous (mapRingEquiv f hf hf') :=
  continuous_map.congr fun x ↦ (mapRingEquiv_apply f hf hf' x).symm

end MapRingEquiv

section MapAlg

variable {R : Type*} [CommSemiring R]
  {α β : Type*} [Ring α] [UniformSpace α] [IsTopologicalRing α] [IsUniformAddGroup α]
  [Algebra R α] [UniformContinuousConstSMul R α]
  [Ring β] [UniformSpace β] [IsTopologicalRing β] [IsUniformAddGroup β]
  [Algebra R β] [UniformContinuousConstSMul R β]

variable {γ : Type*} [Ring γ] [UniformSpace γ] [IsTopologicalRing γ] [IsUniformAddGroup γ]
  [Algebra R γ] [UniformContinuousConstSMul R γ]

end MapAlg

/-! ## Completions of nonunital rings and star structures -/

noncomputable section NonUnital

open IsDenseInducing Function

/-! ### Multiplication -/

section Mul

variable {α : Type*} [UniformSpace α]

/-- Multiplication on the completion: the extension by continuity of multiplication on the dense
image of `α`. For a ring with unit it is Mathlib's `UniformSpace.Completion.mul`. -/
instance instMul [Mul α] : Mul (Completion α) :=
  ⟨curry <| (isDenseInducing_coe.prodMap isDenseInducing_coe).extend ((↑) ∘ uncurry (· * ·))⟩

variable [NonUnitalNonAssocRing α] [IsTopologicalRing α] [IsUniformAddGroup α]

end Mul

section NonUnitalRing

variable {α : Type*} [UniformSpace α] [NonUnitalRing α] [IsTopologicalRing α]
  [IsUniformAddGroup α]

end NonUnitalRing

/-! ### Star rings -/

section StarRing

variable {α : Type*} [UniformSpace α] [NonUnitalNonAssocRing α] [IsTopologicalRing α]
  [IsUniformAddGroup α] [StarRing α] [ContinuousStar α]

end StarRing

end NonUnital

variable (S : Type*) [Ring S] [UniformSpace S] [IsTopologicalRing S] [IsUniformAddGroup S]
  [CompleteSpace S] [T0Space S]

section Algebra

variable (R : Type*) [CommSemiring R] [Algebra R S] [UniformContinuousConstSMul R S]

end Algebra

end UniformSpace.Completion

namespace TauCeti

end TauCeti
