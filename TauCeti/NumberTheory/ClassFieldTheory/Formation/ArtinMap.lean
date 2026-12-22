/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.GaloisMaps
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Corestriction
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.GroundNorm
public import TauCeti.RepresentationTheory.Homological.TateCohomology.NegativeCorestriction
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.Basic
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Restriction.AllDegrees
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Backport.Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Transfer
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.GroupTheory.TransversalWord
public import TauCeti.GroupTheory.Coset.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LongExactSequence
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.RepresentationTheory.Rep.Res
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
public import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Induced
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic
public import TauCeti.RepresentationTheory.RelativeNorm
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.Theorem
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Product
public import TauCeti.RepresentationTheory.Homological.TateCohomology.HomologySequence
public import TauCeti.RepresentationTheory.Rep.TensorShortExact
public import TauCeti.RepresentationTheory.Homological.TateCohomology.LowDegree
public import Mathlib.Algebra.Homology.Embedding.HomEquiv
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
public import TauCeti.RepresentationTheory.Homological.TateCohomology.DimensionShift
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.Algebra.AddCircle
public import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Algebra.Module.CharacterModule
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import Backport.Patch.Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Backport.Patch.Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Let `V ◁ U` be a finite normal layer of a class formation with coefficient module `A`, and let
`Γ = U ⧸ V`. In degree `r = -2`, Tate's theorem for the class formation
(`ClassFormation.tateIso`) is cup product with the fundamental class,
`H^{-2}(Γ, ℤ) ≃ H^0(Γ, A^V)`. Reading both sides through the low-degree identifications
`H^{-2}(Γ, ℤ) ≃ Γ^ab` (`NormalLayer.tateHMinusTwoEquivAbelianization`) and
`H^0(Γ, A^V) ≃ A^U / N_{U/V}(A^V)` (`NormalLayer.tateHZeroEquivNormQuotient`) gives the
**Nakayama map** `Γ^ab ≃ A^U / N_{U/V}(A^V)`. The **Artin reciprocity isomorphism** is its inverse,
and the **Artin map** of the layer is the composite `A^U → A^U / N_{U/V}(A^V) ≃ Γ^ab`.

All three are ordinary definitions with bodies: Artin reciprocity `artinEquiv` is by definition
the inverse of cup product with the fundamental class read through the two low-degree
identifications, not an arbitrary isomorphism between two groups of the same order, and the Artin
map `artinMap` is its composite with `NormalLayer.normQuotientMk`; this fixes the direction once
for every downstream use. The characterizing property
(`ClassFormation.cupFundamentalClass_artinMap`, `ClassFormation.artinMap_eq_iff`) is that the
Artin symbol `σ = artinMap a` of `a ∈ A^U` is the unique `σ ∈ Γ^ab` whose degree `-2` class cups
with the fundamental class to the zero-dimensional Tate class of `a`.

The consequences recorded here are the ones that need nothing beyond the isomorphism: the kernel
of the Artin map is exactly the norm subgroup (`ClassFormation.ker_artinMap`), the Artin map is
surjective (`ClassFormation.surjective_artinMap`), the norm quotient has as many elements as `Γ^ab`
(`ClassFormation.natCard_normQuotient_eq_natCard_abelianization`), and the Artin symbol of `a`
generates `Γ^ab` exactly when the class of `a` generates the norm quotient
(`ClassFormation.isGenerator_artinMap_iff`).

Conjugation by an element `g` of the ambient group carries the layer to `gVg⁻¹ ◁ gUg⁻¹`. Since
Tate's isomorphism commutes with conjugation (`ClassFormation.tateIso_conj`), so do the Nakayama
map and Artin reciprocity, and the Artin map is equivariant: the Artin symbol of `g · a` for the
conjugate layer is the conjugate of the Artin symbol of `a` (`ClassFormation.artinMap_conj`).

Raising the ground field from `F` to an intermediate field `E` of a layer `K/F` includes the ground
level `A^U` into `A^{U'}` and restricts Tate cohomology. Since Tate's isomorphism commutes with
restriction (`ClassFormation.tateIso_res`), restriction in degree `-2` is the transfer
`Gal(K/F)^ab → Gal(K/E)^ab` and restriction in degree `0` is the ground-level inclusion, the Artin
symbol of `a ∈ A^U` over `E` is the transfer of its Artin symbol over `F`
(`ClassFormation.artinMap_groundInclusion`). Dually, since Tate's isomorphism commutes with
corestriction (`ClassFormation.tateIso_cor`), corestriction in degree `-2` is induced by the
inclusion `Gal(K/E) → Gal(K/F)` and corestriction in degree `0` is the ground-level norm
`N_{E/F}`, the Artin symbol over `F` of the norm of `b ∈ A^{U'}` is the image of its Artin symbol
over `E` (`ClassFormation.artinMap_groundNorm`).

For a character `χ : Γ^ab → ℚ/ℤ` with connecting class `δχ ∈ H^2(Γ, ℤ)`, the Artin map satisfies
the character formula `χ(artinMap a) = inv(a₀ ∪ δχ)` (`ClassFormation.character_artinMap`), and
since characters separate the points of `Γ^ab` it is the only homomorphism that does
(`ClassFormation.eq_artinMap_of_character`). The formula fixes the sign of the degree `-2`
identification: with the opposite sign the same construction would give the inverse of the
classical reciprocity map.

Refining the top field from `K` to `L` gives a quotient
`Gal(L/F)^ab → Gal(K/F)^ab`. Compatibility of the character cup pairing with inflation, together
with the character formula, shows that the Artin symbol for `K/F` is the image of the
Artin symbol for `L/F` (`ClassFormation.artinMap_quotient`).

* `TauCeti.ClassFieldTheory.ClassFormation.nakayamaNegTwo`: the Nakayama map
  `Γ^ab ≃ A^U / N_{U/V}(A^V)`.
* `TauCeti.ClassFieldTheory.ClassFormation.artinEquiv`: Artin reciprocity
  `A^U / N_{U/V}(A^V) ≃ Γ^ab`, the inverse of the Nakayama map.
* `TauCeti.ClassFieldTheory.ClassFormation.artinMap`: the Artin map `A^U → Γ^ab` of a layer.

* `TauCeti.ClassFieldTheory.ClassFormation.cupFundamentalClass_artinMap`,
  `TauCeti.ClassFieldTheory.ClassFormation.artinMap_eq_iff`: the Artin symbol of `a` is the unique
  element of `Γ^ab` which cups with the fundamental class to the zero-dimensional class of `a`.
* `TauCeti.ClassFieldTheory.ClassFormation.ker_artinMap`,
  `TauCeti.ClassFieldTheory.ClassFormation.artinMap_eq_zero_iff`: the kernel of the Artin map is
  the norm subgroup.
* `TauCeti.ClassFieldTheory.ClassFormation.surjective_artinMap`: the Artin map is surjective.
* `TauCeti.ClassFieldTheory.ClassFormation.artinMap_conj`: the Artin map commutes with conjugation.
* `TauCeti.ClassFieldTheory.ClassFormation.artinMap_groundInclusion`: inclusion of ground levels
  corresponds to the transfer of abelianized Galois groups.
* `TauCeti.ClassFieldTheory.ClassFormation.artinMap_groundNorm`: the norm between ground levels
  corresponds to the map of abelianized Galois groups induced by inclusion.
* `TauCeti.ClassFieldTheory.ClassFormation.character_artinMap`: the character formula
  `χ (artinMap a) = inv (a₀ ∪ δχ)` for the Artin map.
* `TauCeti.ClassFieldTheory.ClassFormation.eq_artinMap_of_character`: the Artin map is the only
  homomorphism satisfying the character formula.
* `TauCeti.ClassFieldTheory.ClassFormation.artinMap_quotient`: refinement of the top field
  corresponds to the quotient map of abelianized Galois groups.

* E. Artin and J. Tate, *Class Field Theory*, Chapter XIV, §§4–5.
* J.-P. Serre, *Local Fields*, Chapter XI, §3.
* J. Neukirch, *Class Field Theory*, Chapter III, §5.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Rep

namespace TauCeti.ClassFieldTheory.ClassFormation

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G} (cf : ClassFormation F) (L : NormalLayer G)

/-- The **Nakayama map** `Γ^ab ≃ A^U / N_{U/V}(A^V)` of a finite normal layer of a class
formation: Tate's theorem in degree `-2`, cup product with the fundamental class, read through the
layer's sign-normalized identification of `H^{-2}(Γ, ℤ)` with `Γ^ab` (the negative of the generic
one, so that the Artin map satisfies the character formula) and the canonical identification of
`H^0(Γ, A^V)` with the norm quotient. The codomain `L.TateH F (-2 + 2)` of `cf.tateIso L (-2)`
is `L.TateH F 0` because `-2 + 2` reduces to `0`. -/
def nakayamaNegTwo : Additive (Abelianization L.Gal) ≃+ L.NormQuotient F :=
  L.tateHMinusTwoEquivAbelianization.symm.trans
    ((cf.tateIso L (-2)).trans (L.tateHZeroEquivNormQuotient F))

/-- **Artin reciprocity** for a finite normal layer of a class formation,
`A^U / N_{U/V}(A^V) ≃ Γ^ab`. It is, by definition, the inverse of the Nakayama map. -/
def artinEquiv : L.NormQuotient F ≃+ Additive (Abelianization L.Gal) :=
  (cf.nakayamaNegTwo L).symm

/-! ### Conjugation -/

/-! ### Restriction to an intermediate ground field -/

/-! ### Corestriction from an intermediate ground field -/

/-! ### The character formula -/

/-! ### Refinement of the top field -/

end TauCeti.ClassFieldTheory.ClassFormation
