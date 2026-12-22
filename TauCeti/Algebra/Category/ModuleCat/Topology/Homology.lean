/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Topology.Homology
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.Topology.Algebra.Module.Quotient
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Backport.Patch.Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Basic


/-!
Mathlib proves that `TopModuleCat R` is a `CategoryWithHomology` by exhibiting, for a short
complex `S`, the kernel `TopModuleCat.ker S.g` with its subspace topology and the cokernel
`TopModuleCat.coker` with its quotient topology as left and right homology data. On the cycles
side the resulting identification is available generically, as
`ShortComplex.isoCyclesOfIsLimit (TopModuleCat.isLimitKer S.g) : TopModuleCat.ker S.g ≅ S.cycles`;
on the homology side there is no such generic statement, so this file names it:
`ShortComplex.homologyIsoCoker` identifies `S.homology` with the honest cokernel of `S.toCycles`.
Mathlib's `ShortComplex.homologyIsoCokernelLift` is the analogous statement for the *categorical*
`cokernel`, which says nothing about which topology that object carries; the point of the
isomorphism below is that the topology is the quotient topology on a cokernel.

Two consequences are recorded. The first is that the cycles really are a submodule of the middle
term and the homology really is a quotient of the cycles: `ShortComplex.iCycles_injective`,
`ShortComplex.homologyπ_surjective` and `ShortComplex.homologyπ_eq_zero_iff` describe the cycle
inclusion and the class map elementwise. The surjectivity does not follow from
`ShortComplex.homologyπ` being an epimorphism, since an epimorphism of topological modules need
not be surjective.

The second is that homology in `TopModuleCat R` inherits discreteness: a short
complex whose middle term is discrete has discrete cycles and discrete homology, and likewise
degreewise for a homological complex. This is what makes continuous cohomology of a discrete
representation of a compact group an isomorphism problem between *discrete* topological modules
rather than between the quotient topologies the cochain spaces happen to carry.

Both identifications are then turned into elementwise constructors. `ShortComplex.cyclesMkOfEq`
builds the cycle determined by an element of the middle term killed by `S.g`; it is the
counterpart, for `TopModuleCat R`, of Mathlib's `CategoryTheory.ShortComplex.cyclesMk`, which asks
for an abelian category and so does not apply here. `ShortComplex.descHomologyₗ` descends a linear
map out of the cycles that vanishes on the kernel of the class map to a linear map out of the
homology; unlike Mathlib's `CategoryTheory.ShortComplex.descHomology` it produces a *linear* map
into an arbitrary module rather than a morphism of `TopModuleCat R`, which is what a bilinear
operation on homology, such as a cup product, needs in its first variable. Both have degreewise
forms for a homological complex. `HomologicalComplex.homologyMap_homologyπ_cyclesMkOfEq` describes
the induced map on homology on the class of an elementwise cocycle. After forgetting topologies,
`HomologicalComplex.forget₂_cyclesMk_iCycles` identifies a cycle with the cycle built by Mathlib's
`HomologicalComplex.cyclesMk` on the complex of modules, and
`ShortComplex.forget₂_mapHomologyIso_hom_homologyπ` identifies the classes.
-/

public section

open CategoryTheory Limits

namespace TopModuleCat

variable {R : Type*} [Ring R] [TopologicalSpace R]

/-- The continuous linear equivalence underlying an isomorphism of topological modules acts as the
forward morphism of the isomorphism. -/
@[simp]
theorem _root_.CategoryTheory.Iso.toContinuousLinearEquiv_apply {X Y : TopModuleCat R} (e : X ≅ Y)
    (x : X) : e.toContinuousLinearEquiv x = e.hom x :=
  rfl

end TopModuleCat

namespace CategoryTheory.ShortComplex

variable {R : Type*} [Ring R] [TopologicalSpace R] (S : ShortComplex (TopModuleCat R))

/-- The homology of a short complex of topological modules is the cokernel of `S.toCycles`,
carrying the quotient topology. -/
noncomputable def homologyIsoCoker : S.homology ≅ TopModuleCat.coker S.toCycles :=
  IsColimit.coconePointUniqueUpToIso S.homologyIsCokernel (TopModuleCat.isColimitCoker S.toCycles)

/-- `homologyIsoCoker` identifies the projection `S.homologyπ` onto homology with the projection
`TopModuleCat.cokerπ` onto the concrete cokernel. -/
@[reassoc (attr := simp)]
theorem homologyπ_comp_homologyIsoCoker_hom :
    S.homologyπ ≫ (homologyIsoCoker S).hom = TopModuleCat.cokerπ S.toCycles :=
  IsColimit.comp_coconePointUniqueUpToIso_hom S.homologyIsCokernel
    (TopModuleCat.isColimitCoker S.toCycles) WalkingParallelPair.one

/-- The form of `homologyπ_comp_homologyIsoCoker_hom` facing the inverse isomorphism: the
projection onto the concrete cokernel, followed back into homology, is `S.homologyπ`. -/
@[reassoc (attr := simp)]
theorem cokerπ_comp_homologyIsoCoker_inv :
    TopModuleCat.cokerπ S.toCycles ≫ (homologyIsoCoker S).inv = S.homologyπ :=
  IsColimit.comp_coconePointUniqueUpToIso_inv S.homologyIsCokernel
    (TopModuleCat.isColimitCoker S.toCycles) WalkingParallelPair.one

/-- The class map onto the homology of a short complex of topological modules is surjective: the
homology is a quotient of the cycles, not merely their receptacle of an epimorphism. In
`TopModuleCat R` an epimorphism need not be surjective, so this does not follow from
`CategoryTheory.ShortComplex.homologyπ` being an epimorphism. -/
theorem homologyπ_surjective : Function.Surjective S.homologyπ.hom := by
  intro x
  obtain ⟨y, hy⟩ := TopModuleCat.cokerπ_surjective S.toCycles ((homologyIsoCoker S).hom x)
  refine ⟨y, ?_⟩
  have h := ConcreteCategory.congr_hom (cokerπ_comp_homologyIsoCoker_inv S) y
  simp only [ConcreteCategory.comp_apply] at h
  -- The categorical equality still displays bundled morphism coercions; expose its equality of
  -- underlying values so that the chosen preimage can be substituted.
  change S.homologyπ y = x
  rw [← h, hy, Iso.hom_inv_id_apply]

/-- A cycle of a short complex of topological modules has trivial homology class exactly when it
is a boundary. -/
theorem homologyπ_eq_zero_iff {x : S.cycles} :
    S.homologyπ x = 0 ↔ x ∈ Set.range S.toCycles.hom := by
  rw [← (homologyIsoCoker S).toContinuousLinearEquiv.map_eq_zero_iff]
  have h := ConcreteCategory.congr_hom (homologyπ_comp_homologyIsoCoker_hom S) x
  simp only [ConcreteCategory.comp_apply] at h
  -- Normalize the bundled composite to its underlying function before using the concrete
  -- quotient's zero criterion.
  change (homologyIsoCoker S).hom (S.homologyπ x) = 0 ↔ _
  rw [h, TopModuleCat.hom_cokerπ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact LinearMap.mem_range

/-- The inclusion of the cycles of a short complex of topological modules into its middle term is
injective: two cycles with the same underlying element of the middle term are equal, so equalities
between cycles can be checked after applying `S.iCycles`. -/
theorem iCycles_injective : Function.Injective S.iCycles.hom :=
  ConcreteCategory.injective_of_mono_of_preservesPullback
    ((forget₂ (TopModuleCat R) TopCat).map S.iCycles)

/-- The cycles of a short complex of topological modules with discrete middle term are discrete. -/
theorem discreteTopology_cycles [DiscreteTopology S.X₂] : DiscreteTopology S.cycles :=
  -- the point of the kernel fork is `TopModuleCat.ker S.g` by definition, but not syntactically,
  -- so the ascription is what lets the subtype topology be found by instance search
  let e : S.cycles ≅ TopModuleCat.ker S.g :=
    (S.isoCyclesOfIsLimit (TopModuleCat.isLimitKer S.g)).symm
  e.toContinuousLinearEquiv.toHomeomorph.isEmbedding.discreteTopology

/-- The homology of a short complex of topological modules with discrete middle term is
discrete. -/
theorem discreteTopology_homology [DiscreteTopology S.X₂] : DiscreteTopology S.homology :=
  have := discreteTopology_cycles S
  (homologyIsoCoker S).toContinuousLinearEquiv.toHomeomorph.isEmbedding.discreteTopology

/-- The cycle of a short complex of topological modules determined by an element of the middle
term killed by `S.g`. This is the counterpart for `TopModuleCat R` of Mathlib's
`CategoryTheory.ShortComplex.cyclesMk`, which requires an abelian category. -/
noncomputable def cyclesMkOfEq (x : S.X₂) (hx : S.g x = 0) : S.cycles :=
  (S.isoCyclesOfIsLimit (TopModuleCat.isLimitKer S.g)).hom ⟨x, hx⟩

section descHomology

variable {W : Type*} [AddCommGroup W] [Module R W]

end descHomology

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {R : Type*} [Ring R] [TopologicalSpace R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (TopModuleCat R) c) (n : ι)

/-- The class map onto the degreewise homology of a homological complex of topological modules is
surjective. -/
theorem homologyπ_surjective [K.HasHomology n] : Function.Surjective (K.homologyπ n).hom :=
  ShortComplex.homologyπ_surjective (K.sc n)

/-- A cycle of a homological complex of topological modules has trivial homology class exactly
when it is a boundary, `m` being the degree preceding `n`. -/
theorem homologyπ_eq_zero_iff [K.HasHomology n] {m : ι} (hm : c.prev n = m)
    {x : K.cycles n} : K.homologyπ n x = 0 ↔ x ∈ Set.range (K.toCycles m n).hom := by
  subst hm
  exact ShortComplex.homologyπ_eq_zero_iff (K.sc n)

/-- The inclusion of the degree-`n` cycles of a homological complex of topological modules into
its degree-`n` term is injective. -/
theorem iCycles_injective : Function.Injective (K.iCycles n).hom :=
  ShortComplex.iCycles_injective (K.sc n)

/-- A homological complex of topological modules that is discrete in degree `n` has discrete
homology in degree `n`. -/
theorem discreteTopology_homology [DiscreteTopology (K.X n)] : DiscreteTopology (K.homology n) :=
  have : DiscreteTopology (K.sc n).X₂ := ‹DiscreteTopology (K.X n)›
  ShortComplex.discreteTopology_homology (K.sc n)

section Elementwise

variable {n}

/-- The degree-`n` cycle of a homological complex of topological modules determined by an element
of degree `n` killed by the differential to the next degree `j`. This is the counterpart for
`TopModuleCat R` of Mathlib's `HomologicalComplex.cyclesMk`, which requires an abelian category. -/
noncomputable def cyclesMkOfEq (x : K.X n) (j : ι) (hj : c.next n = j) (hx : (K.d n j).hom x = 0) :
    K.cycles n :=
  (K.sc n).cyclesMkOfEq x (by subst hj; exact hx)

section descHomology

variable {W : Type*} [AddCommGroup W] [Module R W]

end descHomology

end Elementwise

end HomologicalComplex

/-! ### Cycles and classes after forgetting topologies -/

universe u v

namespace CategoryTheory.ShortComplex

variable {R : Type u} [Ring R] [TopologicalSpace R] (S : ShortComplex (TopModuleCat.{v} R))

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {R : Type u} [Ring R] [TopologicalSpace R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (TopModuleCat.{v} R) c)

end HomologicalComplex
