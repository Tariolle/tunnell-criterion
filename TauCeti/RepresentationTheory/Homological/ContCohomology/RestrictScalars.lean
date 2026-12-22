/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.RepresentationTheory.Continuous.TopRep
public import TauCeti.RepresentationTheory.Continuous.TopRep.RestrictScalars
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Action.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.RepresentationTheory.Continuous.Basic


/-!
Mathlib's `continuousCohomology n X`, for `X : TopRep k G`, is the homology of the complex of
homogeneous cochains, a complex of topological `k`-modules built from the iterated coinduction
`C(G, C(G, …, X.V))` and its invariants. Forgetting the scalars, that is reading `X` as a
continuous representation on the underlying topological abelian group `X.V`, gives an object
`TopRep.restrictScalarsInt.obj X` of `TopRep ℤ G`, and this file proves that its continuous
cohomology is the underlying topological abelian group of the continuous cohomology of `X`:

```text
continuousCohomology n (TopRep.restrictScalarsInt.obj X)
  ≅ TopModuleCat.restrictScalarsInt.obj (continuousCohomology n X).
```

The identification is available at every level of the construction, not only on cohomology: the
coinduced resolution of the underlying additive representation is the underlying additive
resolution (`TopRep.resolutionXRestrictScalarsIntIso`, compatible with the differentials), the
complex of homogeneous cochains of the underlying additive representation is the image of the
complex of homogeneous cochains under the functor forgetting the scalars
(`TopRep.homogeneousCochainsRestrictScalarsIntIso`), and the cocycles are identified by
`TauCeti.ContCohomology.cocyclesRestrictScalarsIntIso`. A consumer holding a cocycle of `X` can
read it as a cocycle of the underlying additive representation and compare the two classes through
`TauCeti.ContCohomology.π_comp_restrictScalarsIntIso_hom`.

The point of the statement is that the calculus of continuous cohomology, with its explicit low
degree cocycles, its long exact sequences and its comparison with discrete group cohomology, is
developed for coefficients in `TopRep ℤ G`, in particular for the discrete modules
`TauCeti.ofDiscreteModule ℤ G M`, while the coefficient objects of the pro-`p` theory, such as the
trivial representation on `𝔽_p`, are objects of `TopRep (ZMod p) G` so that their cohomology is a
vector space over `𝔽_p`. The isomorphism here, together with
`TauCeti.ContCohomology.ofDiscreteModule_eq_restrictScalarsInt_obj`, which identifies the
underlying additive representation of a discrete `X` with `TauCeti.ofDiscreteModule ℤ G X.V`, is
what lets every result of the first kind be applied to coefficients of the second kind.

* `TopRep.resolutionXRestrictScalarsIntIso`: the coinduced resolution of the underlying additive
  representation is the underlying additive resolution.
* `TopRep.homogeneousCochainsRestrictScalarsIntIso`: the homogeneous cochains of the underlying
  additive representation are the image of the homogeneous cochains under forgetting the scalars.
* `TauCeti.ContCohomology.restrictScalarsIntIso`: continuous cohomology commutes with forgetting
  the scalars, as an isomorphism in `TopModuleCat ℤ`;
  `TauCeti.ContCohomology.cocyclesRestrictScalarsIntIso` is the corresponding identification of
  the cocycles.
* `TauCeti.ContCohomology.ofDiscreteModuleRestrictScalarsIntIso`: for a discrete `X`, the
  continuous cohomology of `ofDiscreteModule ℤ G X.V` is the underlying topological abelian group
  of the continuous cohomology of `X`; `subsingleton_continuousCohomology_ofDiscreteModule_iff`
  and `nontrivial_continuousCohomology_ofDiscreteModule_iff` read it on vanishing, and
  `TauCeti.ContCohomology.ofDiscreteModuleCocyclesRestrictScalarsIntIso` is the corresponding
  identification of the cocycles.

* `TopRep.d_comp_resolutionXRestrictScalarsIntIso_hom`: the identification of the resolutions
  commutes with the differentials.
* `TauCeti.ContCohomology.π_comp_restrictScalarsIntIso_hom`: the isomorphism carries the class of
  a cocycle to the class of the corresponding cocycle, and
  `TauCeti.ContCohomology.cocyclesRestrictScalarsIntIso_hom_comp_map_iCycles` identifies the
  corresponding cocycle as the same homogeneous cochain;
  `TauCeti.ContCohomology.π_comp_ofDiscreteModuleRestrictScalarsIntIso_hom` and
  `TauCeti.ContCohomology.iCycles_ofDiscreteModuleCocyclesRestrictScalarsIntIso_hom_apply` are
  the corresponding statements for a discrete `X`. The additive equivalences
  `TauCeti.ContCohomology.restrictScalarsIntEquiv`,
  `TauCeti.ContCohomology.cocyclesRestrictScalarsIntEquiv` and
  `TauCeti.ContCohomology.ofDiscreteModuleRestrictScalarsIntEquiv` between the carriers are the
  isomorphisms on elements; they act through the values of the iterated function spaces
  (`TopRep.resolutionXRestrictScalarsIntIso_succ_hom_apply`,
  `TauCeti.ContCohomology.iCycles_cocyclesRestrictScalarsIntEquiv_zero_apply` and its analogues
  in degrees one and two,
  `TauCeti.ContCohomology.restrictScalarsIntEquiv_π`).
* `TauCeti.ContCohomology.coeffMap_comp_restrictScalarsIntIso_hom`: the isomorphism is natural in
  the representation, with respect to the coefficient maps
  `TauCeti.ContinuousCohomology.coeffMap`;
  `TopRep.cochainsMap_comp_homogeneousCochainsRestrictScalarsIntIso_hom` and
  `TauCeti.ContCohomology.cocyclesMap_comp_cocyclesRestrictScalarsIntIso_hom` are the
  corresponding statements for the cochains and the cocycles.
* `TauCeti.ContCohomology.map_comp_restrictScalarsIntIso_hom_of_hom`: the isomorphism is also
  natural with respect to the simultaneous change of group and coefficients
  `ContinuousCohomology.map phi f` along a continuous homomorphism `phi : H →ₜ* G`, with the
  scalar-restricted coefficient map `TopRep.resRestrictScalarsIntMap phi f`. This is what
  transfers statements about change-of-group maps, such as Shapiro's lemma, from discrete
  `ℤ`-modules to coefficients over an arbitrary ring.
* `TauCeti.ContCohomology.ofDiscreteModule_eq_restrictScalarsInt_obj`: for a discrete `X`, the
  underlying additive representation is `TauCeti.ofDiscreteModule ℤ G X.V`.

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. I, §2: the
  cohomology of a profinite group with coefficients in a discrete module is computed by continuous
  cochains valued in the underlying abelian group; no scalars enter the construction.
-/

public section

open CategoryTheory ContRepresentation

namespace TopRep

open _root_.ContinuousCohomology

variable {k : Type*} [Ring k] [TopologicalSpace k] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-! ### The resolution -/

/-- The coinduced resolution of the underlying additive representation of `X` is the underlying
additive resolution of `X`, degree by degree: in degree `n` both sides are the representation on
the iterated function space `C(G, C(G, …, X.V))`. -/
noncomputable def resolutionXRestrictScalarsIntIso (X : TopRep k G) :
    ∀ n : ℕ, resolutionX (restrictScalarsInt.obj X) n ≅ restrictScalarsInt.obj (resolutionX X n)
  | 0 => Iso.refl _
  | n + 1 =>
    (coind₁Functor ℤ G).mapIso (resolutionXRestrictScalarsIntIso X n) ≪≫
      coind₁RestrictScalarsIntIso (resolutionX X n)

/-- In degree zero the identification of the resolutions is the identity. -/
@[simp]
theorem resolutionXRestrictScalarsIntIso_zero (X : TopRep k G) :
    resolutionXRestrictScalarsIntIso X 0 = Iso.refl _ :=
  (rfl)

/-- In degree `n + 1` the identification of the resolutions is the coinduction of the
identification in degree `n`, followed by the identification of the coinduced representations. -/
theorem resolutionXRestrictScalarsIntIso_succ (X : TopRep k G) (n : ℕ) :
    resolutionXRestrictScalarsIntIso X (n + 1) =
      (coind₁Functor ℤ G).mapIso (resolutionXRestrictScalarsIntIso X n) ≪≫
        coind₁RestrictScalarsIntIso (resolutionX X n) :=
  (rfl)

/-- The identification of the resolutions commutes with the differentials of the resolution. -/
@[reassoc]
theorem d_comp_resolutionXRestrictScalarsIntIso_hom (X : TopRep k G) (n : ℕ) :
    d (restrictScalarsInt.obj X) n ≫ (resolutionXRestrictScalarsIntIso X (n + 1)).hom =
      (resolutionXRestrictScalarsIntIso X n).hom ≫ restrictScalarsInt.map (d X n) := by
  -- `simp` cannot drive the inductive step: `coind₁Functor` is an abbreviation, which `simp`
  -- unfolds to `ofHom (coind₁Map _)` before the naturality lemmas, stated for
  -- `(coind₁Functor ℤ G).map`, can apply. The rewrites below unfold the two recursions,
  -- reassociate, and apply those lemmas.
  induction n with
  | zero =>
    simp only [resolutionXRestrictScalarsIntIso_succ, resolutionXRestrictScalarsIntIso_zero,
      d_zero, Iso.trans_hom, Functor.mapIso_hom, Iso.refl_hom, Category.id_comp]
    exact coind₁ι_comp_coind₁RestrictScalarsIntIso_hom X
  | succ n ih =>
    rw [d_succ, d_succ, resolutionXRestrictScalarsIntIso_succ X (n + 1), Iso.trans_hom,
      Functor.mapIso_hom, Preadditive.sub_comp, Functor.map_sub, Preadditive.comp_sub]
    congr 1
    · -- the unit `coind₁ι` is natural, and compatible with forgetting the scalars
      rw [← coind₁ι_app, ← coind₁ι_app, ← NatTrans.naturality_assoc, Functor.id_map, coind₁ι_app,
        coind₁ι_app, coind₁ι_comp_coind₁RestrictScalarsIntIso_hom]
    · -- the coinduction of the differential, by the induction hypothesis
      rw [← Functor.map_comp_assoc, ih, Functor.map_comp_assoc,
        coind₁Functor_map_comp_coind₁RestrictScalarsIntIso_hom,
        resolutionXRestrictScalarsIntIso_succ X n, Iso.trans_hom, Functor.mapIso_hom,
        Category.assoc]

/-! ### The homogeneous cochains -/

/-- The complex of homogeneous cochains of the underlying additive representation of `X` is the
image of the complex of homogeneous cochains of `X` under the functor forgetting the scalars. -/
noncomputable def homogeneousCochainsRestrictScalarsIntIso (X : TopRep k G) :
    homogeneousCochains (restrictScalarsInt.obj X) ≅
      (TopModuleCat.restrictScalarsInt.mapHomologicalComplex _).obj (homogeneousCochains X) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (invariantsFunctor ℤ G).mapIso (resolutionXRestrictScalarsIntIso X (n + 1)) ≪≫
      invariantsRestrictScalarsIntIso (resolutionX X (n + 1)))
    (by
      rintro i j (rfl : i + 1 = j)
      rw [Functor.mapHomologicalComplex_obj_d, homogeneousCochains.d_eq,
        homogeneousCochains.d_eq, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom,
        Functor.mapIso_hom, Category.assoc, invariantsRestrictScalarsIntIso_hom_comp_map,
        ← Functor.map_comp_assoc, ← d_comp_resolutionXRestrictScalarsIntIso_hom,
        Functor.map_comp_assoc])

/-! ### Naturality -/

section Naturality

open ContinuousCohomology

variable {X Y : TopRep k G} (f : X ⟶ Y)

end Naturality

end TopRep

namespace TauCeti.ContCohomology

open TopRep _root_.ContinuousCohomology
open TauCeti.ContinuousCohomology (coeffMap coeffMap_def)

variable {k : Type*} [Ring k] [TopologicalSpace k] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (X : TopRep k G) (n : ℕ)

/-! ### Continuous cohomology -/

/-- **Continuous cohomology does not see the scalars.** The continuous cohomology of the
underlying additive representation of `X` is the underlying topological abelian group of the
continuous cohomology of `X`. -/
noncomputable def restrictScalarsIntIso :
    continuousCohomology n (restrictScalarsInt.obj X) ≅
      TopModuleCat.restrictScalarsInt.obj (continuousCohomology n X) :=
  HomologicalComplex.homologyMapIso (homogeneousCochainsRestrictScalarsIntIso X) n ≪≫
    ((homogeneousCochains X).sc n).mapHomologyIso TopModuleCat.restrictScalarsInt

/-- The cocycles of the underlying additive representation of `X` are the underlying topological
abelian group of the cocycles of `X`. -/
noncomputable def cocyclesRestrictScalarsIntIso :
    cocycles (restrictScalarsInt.obj X) n ≅ TopModuleCat.restrictScalarsInt.obj (cocycles X n) :=
  HomologicalComplex.cyclesMapIso (homogeneousCochainsRestrictScalarsIntIso X) n ≪≫
    ((homogeneousCochains X).sc n).mapCyclesIso TopModuleCat.restrictScalarsInt

/-- The cocycles of the underlying additive representation of `X` are the cocycles of `X`, as an
additive equivalence between the carriers. -/
noncomputable def cocyclesRestrictScalarsIntEquiv :
    cocycles (restrictScalarsInt.obj X) n ≃+ cocycles X n :=
  (cocyclesRestrictScalarsIntIso X n).toContinuousLinearEquiv.toAddEquiv

variable {X} {Y : TopRep k G} (f : X ⟶ Y)

end TauCeti.ContCohomology

namespace TopRep

open _root_.ContinuousCohomology

universe u v

variable {R : Type v} [Ring R] [TopologicalSpace R]
  {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep.{u} R G} {Y : TopRep.{u} R H}
  (phi : H →ₜ* G) (f : TopRep.res (phi : H →* G) X ⟶ Y)

end TopRep

namespace TauCeti.ContCohomology

universe u v

variable {R : Type v} [Ring R] [TopologicalSpace R]
  {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep.{u} R G} {Y : TopRep.{u} R H}
  (phi : H →ₜ* G) (f : TopRep.res (phi : H →* G) X ⟶ Y) (n : ℕ)

end TauCeti.ContCohomology

/-! ### Discrete coefficients -/

namespace TauCeti.ContCohomology

open TopRep

variable {k : Type*} [Ring k] [TopologicalSpace k] {G : Type*} [Monoid G]

attribute [local instance] TopRep.distribMulAction

/-- For a discrete `X`, the operators of the underlying additive representation of `X` are those
of the object attached by the discrete coefficient dictionary to `X.V` with the action read off
from `X`. -/
theorem ofDiscreteModule_ρ_eq_restrictScalarsInt_obj_ρ (X : TopRep k G) [DiscreteTopology X.V] :
    (ofDiscreteModule ℤ G X.V).ρ = (restrictScalarsInt.obj X).ρ :=
  DFunLike.ext _ _ fun g ↦ ContinuousLinearMap.ext fun (x : X.V) ↦
    ((ofDiscreteModule_ρ_apply_apply (R := ℤ) g x).trans
      (TopRep.distribMulAction_smul X g x)).trans (restrictScalarsInt_obj_ρ_apply X g x).symm

/-- For a discrete `X`, the underlying additive representation of `X` is the object attached by
the discrete coefficient dictionary to `X.V` with the action read off from `X`. Together with
`restrictScalarsIntIso`, this applies every statement about the coefficients
`TauCeti.ofDiscreteModule ℤ G M` to the continuous cohomology of `X`. -/
theorem ofDiscreteModule_eq_restrictScalarsInt_obj (X : TopRep k G) [DiscreteTopology X.V] :
    ofDiscreteModule ℤ G X.V = restrictScalarsInt.obj X :=
  -- This is not `ofDiscreteModule_eq_self (restrictScalarsInt.obj X)`: that statement carries the
  -- module structure and the derived action of `restrictScalarsInt.obj X`, whereas a consumer
  -- holds `X.V` with its canonical `ℤ`-module structure and the action derived from `X`.
  -- Both sides are `TopRep.of` of their operators, so they agree as soon as the operators do.
  congrArg (TopRep.of (X := X.V)) (ofDiscreteModule_ρ_eq_restrictScalarsInt_obj_ρ X)

end TauCeti.ContCohomology

namespace TauCeti.ContCohomology

open TopRep _root_.ContinuousCohomology

attribute [local instance] TopRep.distribMulAction

variable {k : Type*} [Ring k] [TopologicalSpace k] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (X : TopRep k G) [DiscreteTopology X.V] (n : ℕ)

/-- **The continuous cohomology of a discrete representation over any scalars is that of its
carrier as a discrete `ℤ`-module**, with the action read off from `X`: the composite of
`ofDiscreteModule_eq_restrictScalarsInt_obj` and `restrictScalarsIntIso`. -/
noncomputable def ofDiscreteModuleRestrictScalarsIntIso :
    continuousCohomology n (ofDiscreteModule ℤ G X.V) ≅
      TopModuleCat.restrictScalarsInt.obj (continuousCohomology n X) :=
  eqToIso (congrArg (continuousCohomology n) (ofDiscreteModule_eq_restrictScalarsInt_obj X)) ≪≫
    restrictScalarsIntIso X n

/-- The continuous cohomology of the carrier of a discrete `X` as a discrete `ℤ`-module is the
continuous cohomology of `X`, as an additive equivalence between the carriers. -/
noncomputable def ofDiscreteModuleRestrictScalarsIntEquiv :
    continuousCohomology n (ofDiscreteModule ℤ G X.V) ≃+ continuousCohomology n X :=
  (ofDiscreteModuleRestrictScalarsIntIso X n).toContinuousLinearEquiv.toAddEquiv

end TauCeti.ContCohomology
