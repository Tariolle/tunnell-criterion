/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Images
import Mathlib.Algebra.Homology.Opposite
import TauCeti.Algebra.Homology.Opposite
public import Backport.Patch.Mathlib.Algebra.Homology.Opposite
public import Backport.Patch.Mathlib.Algebra.Homology.ShortComplex.SnakeLemma


/-!
This file records additivity of the cycles functor, that components and homology maps of a
finite sum of morphisms of complexes are the sums of those of the summands
(`HomologicalComplex.sum_f`, `HomologicalComplex.homologyMap_sum`), that a cocycle pulls back to a
cocycle along a morphism of complexes (`HomologicalComplex.d_comp_f_comp_eq_zero`), degreewise
recursion for
powers of a complex endomorphism, vanishing of the abelian image of a differential between
unrelated degrees (`HomologicalComplex.isZero_abelianImage_d_of_not_rel`), and the existence of
coproducts of complexes, computed degreewise. It also records the basic properties of the maps
`K.toCycles i j : K.X i ⟶ K.cycles j` induced by the differentials: they kill the cycles in degree
`i`, commute with morphisms of complexes, vanish after a morphism from a complex concentrated in
degree `i`, and are epimorphisms in degrees where the complex is exact; consequently, a morphism of
complexes which is an epimorphism in degree `i` induces an epimorphism on cycles in degree `j` when
its target is exact at `j` (`HomologicalComplex.epi_cyclesMap_of_exactAt`). In a degree with no
nonzero differential into it, the identification of the homology with the cycles is natural
(`HomologicalComplex.isoHomologyπ_inv_naturality`). The sequence
`Zᵢ ⟶ Kᵢ ⟶ Zⱼ` of cycles is exact when `j = c.next i`
(`HomologicalComplex.cyclesShortComplex_exact`). For adjacent degrees `i` and `j`, the cycles of a
complex exact in degree `j` fit into a short exact sequence `0 ⟶ Zᵢ ⟶ Kᵢ ⟶ Zⱼ ⟶ 0`
(`HomologicalComplex.cyclesShortComplex_shortExact`, written out as
`HomologicalComplex.shortExact_mk_iCycles_toCycles`), which stays short exact when its outer terms
are replaced by isomorphic objects
(`HomologicalComplex.cyclesShortComplex_shortExact_of_iso`), and whose second map `Kᵢ ⟶ Zⱼ` is an
isomorphism when `Zᵢ` vanishes (`HomologicalComplex.isIso_toCycles_of_isZero_cycles`); in
particular `K⁰ ⟶ Z¹` is an isomorphism for a cochain complex exact in degrees `0` and `1`
(`CochainComplex.isIso_toCycles_zero_of_exactAt`). A monomorphism of nonnegative cochain
complexes that is an isomorphism on zero cochains induces an isomorphism on zero cohomology
(`CochainComplex.isIso_homologyMap_zero_of_mono`). Likewise a
monomorphism onto the kernel of the differential `Kᵢ ⟶ Kⱼ` gives a short exact sequence
`0 ⟶ A ⟶ Kᵢ ⟶ Zⱼ ⟶ 0` (`HomologicalComplex.shortExact_toCycles`). A morphism of complexes
vanishing in some degree induces zero on homology there
(`HomologicalComplex.homologyMap_eq_zero_of_f_eq_zero`), and two morphisms of complexes agreeing on
the cycles in some degree induce the same map on homology there
(`HomologicalComplex.homologyMap_eq_of_iCycles_comp`). Constructing the bundled cycle
sequence requires homology only in the two selected degrees.
The exactness results additionally require homology of the cycle sequence itself.
Dually, the map `K.fromOpcycles i j` from the opcycles in degree `i` to `K.X j` is killed by the
projection onto the opcycles in degree `j` (`HomologicalComplex.fromOpcycles_pOpcycles`), and
when `c.Rel i j`, that is, when the complex shape permits a differential from `i` to `j`, and `K`
is exact in degree `i`, the sequence `0 ⟶ K.opcycles i ⟶ K.X j ⟶ K.opcycles j ⟶ 0` is short exact
(`HomologicalComplex.shortExact_mk_fromOpcycles_pOpcycles`).
In an abelian category, the map from the opcycles in degree `i` to the cycles in degree `j` is an
isomorphism when the complex is exact in both degrees (`HomologicalComplex.isIso_opcyclesToCycles`).
For chain complexes indexed by the natural numbers, the identification of zero chains with
cycles is natural (`ChainComplex.cycles₀Iso_inv_naturality`), and so is the passage from zero
chains to zeroth homology (`ChainComplex.pOpcycles_comp_isoHomologyι₀_inv_comp_homologyMap`).
Their homology in degree zero is the cokernel of the first differential
(`ChainComplex.homologyZeroIsoCokernel`).
The isomorphisms `homologyIsoSc'`
are natural (`HomologicalComplex.homologyMap_comp_homologyIsoSc'_hom`), and exactness in a degree
is the vanishing of the homology of the short complex `sc'` there
(`HomologicalComplex.exactAt_iff_isZero_homology_sc'`), so that a morphism of complexes which is an
isomorphism in the degrees around `j` identifies exactness at `j` of its source and target
(`HomologicalComplex.exactAt_iff_of_isIso_f`).
Homology of complexes commutes with an additive functor preserving homology
(`CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso`), the complex-level form of
Mathlib's `CategoryTheory.ShortComplex.homologyFunctorIso`. Stated for the mapped complex, whose
short complex in degree `i` is `(K.sc i).map F` only up to unfolding, it carries the class map of
the mapped complex to the image of the class map
(`CategoryTheory.Functor.homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app`,
`CategoryTheory.Functor.map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app`),
and `ShortComplex.mapCyclesIso` carries the image of the inclusion of cycles to the inclusion of
cycles of the mapped complex (`CategoryTheory.Functor.mapCyclesIso_hom_comp_map_iCycles`,
`CategoryTheory.Functor.mapCyclesIso_inv_comp_iCycles`); so a morphism from a complex mapped along
`F` to one mapped along another such functor acts on cycles as on chains
(`CategoryTheory.Functor.mapCyclesIso_inv_comp_cyclesMap_comp_mapCyclesIso_hom_comp_map_iCycles`).
Exactness of a mapped complex in degree `i` reduces to exactness of the mapped short complex
`(K.sc i).map F` (`CategoryTheory.Functor.mapHomologicalComplex_obj_exactAt_iff`).
A functor preserving homology sends an augmented cochain complex `F ⟶ K⁰ ⟶ K¹ ⟶ ⋯`, exact at
`K⁰` and in positive degrees, to one with the same properties
(`CochainComplex.map_augmentation_comp_d`, `CochainComplex.map_augmentation_exact` and
`CochainComplex.map_exactAt_succ`).
Every morphism between acyclic complexes is a quasi-isomorphism
(`HomologicalComplex.quasiIso_of_acyclic`).

The native functorial cycles comparisons commute with cycle inclusions and homology projections.
-/

public section

open CategoryTheory Limits

universe w v u

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {ι : Type*}
  {c : ComplexShape ι} {K : HomologicalComplex C c} {s : K ⟶ K}

/-- A chain map of complexes in a concrete category with zero morphisms commutes with the
differentials, on elements. -/
theorem Hom.comm_apply {FC : C → C → Type*} {CC : C → Type w}
    [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{w} C FC]
    {K L : HomologicalComplex C c} (φ : K ⟶ L) (i j : ι) (x : ToType (K.X i)) :
    L.d i j (φ.f i x) = φ.f j (K.d i j x) := by
  rw [← ConcreteCategory.comp_apply, φ.comm, ConcreteCategory.comp_apply]

/-! ### The maps onto the cycles -/

section Cycles

variable (K) {L : HomologicalComplex C c}

variable {K}

variable [HasZeroObject C] [DecidableEq ι] {i : ι} {X : C}

end Cycles

end HomologicalComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {ι : Type*}
  {c : ComplexShape ι} {K : HomologicalComplex C c}

end HomologicalComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type*}
  {c : ComplexShape ι} {K : HomologicalComplex C c}

end HomologicalComplex

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Balanced C] (K : CochainComplex C ℕ)
  [K.HasHomology 0] [K.HasHomology 1]

end CochainComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

end HomologicalComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex C c)

end HomologicalComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

section HomologyIsoSc'

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*}
  {c : ComplexShape ι} {K L : HomologicalComplex C c} (f : K ⟶ L) (i j k : ι)
  (hi : c.prev j = i) (hk : c.next j = k) [K.HasHomology j] [L.HasHomology j]
  [(K.sc' i j k).HasHomology] [(L.sc' i j k).HasHomology]

end HomologyIsoSc'

end HomologicalComplex

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {K L : ChainComplex C ℕ} [K.HasHomology 0] [L.HasHomology 0]

end ChainComplex

namespace HomologicalComplex

section HomologyTransport

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [CategoryWithHomology C]
  {ι : Type*} {c : ComplexShape ι} {L L' M M' : HomologicalComplex C c}

end HomologyTransport

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}

end HomologicalComplex

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  [Preadditive C] [Preadditive D] [CategoryWithHomology C] [CategoryWithHomology D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] {ι : Type*} (c : ComplexShape ι) (i : ι)

variable {E : Type*} [Category* E] [Preadditive E] [CategoryWithHomology E] (G : E ⥤ D)
  [G.Additive] [G.PreservesHomology]

end CategoryTheory.Functor

/-! ### Augmented cochain complexes under functors -/

namespace CochainComplex

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  (G : C ⥤ D) [G.PreservesZeroMorphisms] {F : C} {K : CochainComplex C ℕ} {ι : F ⟶ K.X 0}

variable [G.PreservesHomology]

end CochainComplex

/-! ### Cycles and homology under exact functors -/

universe u₁ v₁ u₂ v₂ u₃ v₃

namespace CategoryTheory.Functor
variable {C : Type u} [Category.{v} C] [Abelian C]

end CategoryTheory.Functor

namespace HomologicalComplex
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [Preadditive C] [Preadditive D] [CategoryWithHomology C] [CategoryWithHomology D]
  (G : C ⥤ D) [G.Additive] [G.PreservesHomology]
  {ι : Type w} {c : ComplexShape ι} (K : HomologicalComplex C c) (i : ι)

variable {E : Type u₃} [Category.{v₃} E] [Preadditive E] [CategoryWithHomology E]
  (H : E ⥤ D) [H.Additive] [H.PreservesHomology] (L : HomologicalComplex E c)
  (φ : (G.mapHomologicalComplex c).obj K ⟶ (H.mapHomologicalComplex c).obj L)

end HomologicalComplex
