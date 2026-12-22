/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RepresentationTheory.Continuous.TopRep
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Instances.ZMod
public import Backport.Patch.Mathlib.CategoryTheory.Action.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.RepresentationTheory.Continuous.Basic


/-!
An object `X : TopRep R G` carries one continuous operator `X.ρ g` per group element, and nothing
in that data forces the assignment `g ↦ X.ρ g` to be continuous in the group variable. So an
object whose underlying module happens to be discrete can still have non-open point stabilizers,
and there is no dictionary between all of `TopRep R G` and the discrete `G`-modules of Mathlib's
unbundled classes.

This file cuts out the subcategory where such a dictionary does exist. `TauCeti.IsSmoothDiscrete`
says that the underlying module is discrete and that every set `{g | X.ρ g x = x}` is open, which
for a discrete module over a topological *group* is exactly continuity of the action;
`TauCeti.ofDiscreteModule` turns a discrete `G`-module into an object of `TopRep R G`; and on the
discrete `G`-modules whose `G`-action is continuous — not on all of them — the two translations are
shown to be mutually inverse, both on objects and on morphisms.

The construction `TauCeti.ofDiscreteModule` itself is available for every discrete `G`-module
with continuous scalar action `ContinuousSMul R M` (automatic when `R` is discrete, as for the
coefficients `ℤ`), since a discrete module makes each operator continuous whatever the action does
in the group variable. It is only its *smoothness* that needs `ContinuousSMul G M`, and that
hypothesis cannot
be dropped: `TauCeti.not_isSmoothDiscrete_ofDiscreteModule_units_zmod` exhibits a discrete module
with a discontinuous action whose object is discrete but not smooth. So the source side of the
dictionary is the discrete `G`-modules with continuous `G`-action, and the image of the
unrestricted construction is larger than the smooth discrete subcategory.

The general smoothness facts for trivial topological representations also live here, since they
provide the basic examples of smooth discrete objects used by coefficient constructions.

* `TauCeti.ofDiscreteModule`: a discrete `G`-module as an object of `TopRep R G`.
* `TauCeti.IsSmoothDiscrete`: the objects of `TopRep R G` whose underlying module is discrete and
  whose point stabilizers are open.
* `TopRep.distribMulAction`: the `G`-action on the underlying module of an object of
  `TopRep R G`, read off from its operators.
* `TauCeti.ofDiscreteModuleMap`: a `G`-equivariant `R`-linear map of discrete modules as a
  morphism of `TopRep R G`.
* `TauCeti.ofDiscreteModuleSMulMap`: multiplication by a scalar `r`, as an endomorphism of
  `ofDiscreteModule ℤ G M`.
* `TauCeti.ofDiscreteModuleIso`: a `G`-equivariant `R`-linear equivalence of discrete modules as an
  isomorphism of `TopRep R G`.
* `TauCeti.ofDiscreteModulePair`: a compatible pair `(φ : H →* G, f : M →ₗ[R] N)` as the morphism
  `TopRep.res φ (ofDiscreteModule R G M) ⟶ ofDiscreteModule R H N` that
  `ContinuousCohomology.map` consumes.
* `TauCeti.SmoothDiscreteTopRep`, `TauCeti.smoothDiscreteι`: the smooth discrete objects as a full
  subcategory of `TopRep R G`, and its inclusion functor.
* `TauCeti.DiscreteRep`: the discrete `G`-modules with continuous `G`-action as a category, the
  source side of the dictionary in bundled form; its morphisms are Mathlib's
  `Representation.IntertwiningMap`s, and `TauCeti.DiscreteRep.of` bundles an unbundled discrete
  module.
* `TauCeti.toSmoothDiscrete`, `TauCeti.ofSmoothDiscrete`: the two translations as functors;
  `TauCeti.SmoothDiscreteTopRep.of` bundles an unbundled discrete module directly into
  `SmoothDiscreteTopRep`.
* `TauCeti.smoothDiscreteResFunctor`: restriction to a subgroup as a functor between the smooth
  discrete subcategories; `TauCeti.smoothDiscreteResTopRep` is its object map as a transparent
  abbreviation.

* `TauCeti.isSmoothDiscrete_iff_continuousSMul`: for a topological group, smoothness of a discrete
  object is continuity of the action map `G × X.V → X.V`.
* `TauCeti.IsSmoothDiscrete.continuous_conj`: between smooth discrete objects, the conjugates
  `(v, x) ↦ x • φ (x⁻¹ • v)` of every linear map are jointly continuous.
* `TauCeti.isSmoothDiscrete_iff_discreteTopology_and_isContinuous`: the predicate is Mathlib's
  `Action.IsContinuous` together with discreteness, read on `Action (TopModuleCat R) G` through
  `TopRep.toActionTopModFunc`, so the subcategory below is Mathlib's `DiscreteContAction` carried
  across `TopRep.TopRepEquivActionTop` rather than a second notion.
* `TauCeti.ofDiscreteModule_isSmoothDiscrete`: a discrete `G`-module with continuous `G`-action
  lands in the subcategory.
* `TauCeti.ofDiscreteModule_eq_self`: conversely, a discrete object *is* the image of its own
  underlying module.
* `TauCeti.ofDiscreteModuleHomAddEquiv`: morphisms between objects in the image are exactly the
  `G`-equivariant `R`-linear maps.
* `TauCeti.ofDiscreteModuleMap_toDistribMulActionHom`: `ofDiscreteModuleSMulMap` is the image of
  Mathlib's equivariant map `SMulCommClass.toDistribMulActionHom`.
* `TauCeti.ofDiscreteModulePair_eq_of_hom_apply`: the compatible pair is the only morphism with its
  underlying map, which is how statements phrased with it are specialised;
  `TauCeti.ofDiscreteModulePair_heq_of_hom_apply` is its heterogeneous form, for group
  homomorphisms that agree only propositionally.
* `TauCeti.res_ofDiscreteModule`: the dictionary commutes with restriction to a subgroup, on the
  nose.
* `TauCeti.isSmoothDiscrete_of_ρ_apply_eq_self`: a discrete object with trivial action is smooth
  discrete.
* `TauCeti.IsSmoothDiscrete.res`: smoothness is inherited by restriction along a continuous
  homomorphism.
* `TauCeti.isSmoothDiscrete_trivial`: a trivial representation on a discrete module is smooth
  discrete.
* `TauCeti.discreteRepEquivSmoothTopRep`: for a topological group `G`, the two translations are an
  equivalence of categories between `TauCeti.DiscreteRep R G` and
  `TauCeti.SmoothDiscreteTopRep R G`.
* `TauCeti.not_isSmoothDiscrete_ofDiscreteModule_units_zmod`: a discrete object that is not
  smooth, so the subcategory is proper and the continuity hypothesis above is needed.

* The coefficient ring is an arbitrary topological ring `R`, and the group is only a `Monoid`
  wherever the proofs allow. The equivalence of categories is stated for a topological group:
  over a topological monoid, open point stabilizers need not make the action continuous.
* `TauCeti.ofDiscreteModule` takes `R` and `G` explicitly, since neither is determined by the
  module `M` alone.
* `TauCeti.DiscreteRep` carries a field `continuousSMulRing` for `ContinuousSMul R V`, without
  which the underlying module is not an object of `TopModuleCat R` and `TauCeti.ofDiscreteModule`
  does not apply.
* Morphisms of `TauCeti.DiscreteRep` are Mathlib's `Representation.IntertwiningMap`s rather than a
  new structure, continuity being automatic on discrete modules.

The carrier `TopRep` and its functoriality are Mathlib's, and are consumed rather than restated.
-/

public section

/-! ### The action on the underlying module

`TopRep` is Mathlib's type, so its namespace is Mathlib's: the derived action and its companions
sit in the root `TopRep` namespace, not under `TauCeti`, which is what makes `X.distribMulAction`
elaborate as dot notation. -/

namespace TopRep

section Monoid

variable {R : Type*} [Ring R] [TopologicalSpace R] {G : Type*} [Monoid G]

/-- The `G`-action on the underlying module of an object of `TopRep R G`, read off from its
operators. This is the object half of the translation back to Mathlib's unbundled classes. It is
not a global instance; files that need it declare it a `local instance`, as this one does below.
Its behaviour is `TopRep.distribMulAction_smul`; the body is `@[expose]`d only because the round
trip of the dictionary below (`TauCeti.discreteRepEquivSmoothTopRep`) returns an object carrying
this very instance, and identifying it with the one it started from is a definitional step. -/
@[expose, instance_reducible] def distribMulAction (X : TopRep R G) : DistribMulAction G X.V :=
  .compHom X.V X.ρ.toRepresentation

attribute [local instance] distribMulAction

/-- In the derived action, `g • x` is `ρ(g) x`. -/
@[simp] lemma distribMulAction_smul (X : TopRep R G) (g : G) (x : X.V) :
    g • x = X.ρ g x := (rfl)

end Monoid

section ActionTop

variable {R : Type*} [Ring R] [TopologicalSpace R] {G : Type*} [Monoid G] [TopologicalSpace G]

attribute [local instance] distribMulAction

end ActionTop

section Group

variable {R : Type*} [Ring R] [TopologicalSpace R] {G : Type*} [Group G]

attribute [local instance] distribMulAction

/-- The point stabilizers of the derived action, as sets, are the sets `{g | X.ρ g x = x}` that
`TauCeti.IsSmoothDiscrete` is phrased with. This is the bridge between Mathlib's
`MulAction.stabilizer`, in which `continuousSMul_iff_stabilizer_isOpen` is stated, and that
phrasing. -/
lemma coe_stabilizer (X : TopRep R G) (x : X.V) :
    (MulAction.stabilizer G x : Set G) = {g : G | X.ρ g x = x} := (rfl)

end Group

end TopRep

namespace TauCeti

open CategoryTheory

universe u v w

/-! ### Discrete modules as topological representations -/

section OfDiscreteModule

variable (R : Type u) [Ring R] [TopologicalSpace R] (G : Type v) [Monoid G]
  (M : Type w) [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M]

/-- A discrete `G`-module, in Mathlib's unbundled classes, as an object of `TopRep R G`. Every
operator is continuous because the module is discrete, which is all this construction needs
beyond the continuity of the scalar action `ContinuousSMul R M` (automatic when `R` is discrete);
continuity in the group variable is a separate hypothesis `ContinuousSMul G M`, carried by
`TauCeti.ofDiscreteModule_isSmoothDiscrete`. So the result is a discrete object of `TopRep R G`
for any discrete module with `ContinuousSMul R M`, and a *smooth* discrete one as soon as that
hypothesis is available; `TauCeti.not_isSmoothDiscrete_ofDiscreteModule_units_zmod` is a module
where it is not.

This is the continuous counterpart of `Rep.ofDistribMulAction`. The body is `@[expose]`d because a
consumer must see that the underlying module of the result is `M` itself before it can state
anything about the elements of that module. -/
@[expose] def ofDiscreteModule : TopRep R G :=
  .of (ContRepresentation.ofMonoidHom
    { toFun g := ⟨Representation.ofDistribMulAction R G M g, continuous_of_discreteTopology⟩
      map_one' := by ext m; exact one_smul G m
      map_mul' g h := by ext m; exact mul_smul g h m })

/-- The underlying topological module of `TauCeti.ofDiscreteModule` is discrete. This is
`TauCeti.ofDiscreteModule_V` read as an instance: the equality holds by definition but not at
reducible transparency, so instance search cannot find the discreteness of `M` through the
projection on its own. -/
instance : DiscreteTopology (ofDiscreteModule R G M).V := inferInstanceAs (DiscreteTopology M)

variable {R G M}

/-- In `ofDiscreteModule R G M`, the operator of `g` is the given action `m ↦ g • m`. -/
@[simp] lemma ofDiscreteModule_ρ_apply_apply (g : G) (m : M) :
    (ofDiscreteModule R G M).ρ g m = g • m := (rfl)

end OfDiscreteModule

attribute [local instance] TopRep.distribMulAction

/-! ### Smooth discrete objects -/

section IsSmoothDiscrete

variable (R : Type u) [Ring R] [TopologicalSpace R]
  {G : Type v} [Monoid G] [TopologicalSpace G]

/-- An object of `TopRep R G` is **smooth discrete** when its underlying module is discrete and
every point stabilizer `{g | X.ρ g x = x}` is open. For a discrete module over a topological group
the second condition is exactly continuity of the action in the group variable
(`TauCeti.isSmoothDiscrete_iff_continuousSMul`), which the data of `TopRep` does not supply. -/
structure IsSmoothDiscrete (X : TopRep R G) : Prop where
  /-- the underlying module is discrete -/
  discreteTopology : DiscreteTopology X.V
  /-- every point stabilizer is open -/
  stabilizer_isOpen (x : X.V) : IsOpen {g : G | X.ρ g x = x}

variable {R}

/-- Smoothness is inherited by restriction along a continuous homomorphism: the stabilizers of
the restricted object are the preimages under `φ` of the stabilizers of `X`. The restriction is
written `TopRep.of (X.ρ.restrict φ)` rather than `TopRep.res φ X` only so that `G` may be a
monoid: Mathlib declares `TopRep.res` under a `[Group G]` section variable. Nothing is lost,
because `TopRep.res` is a reducible abbreviation for exactly this object, so for a group `G` this
lemma proves the goal `IsSmoothDiscrete R (TopRep.res φ X)` verbatim. -/
lemma IsSmoothDiscrete.res {H : Type*} [Monoid H] [TopologicalSpace H] {φ : H →* G}
    (hφ : Continuous φ) {X : TopRep R G} (hX : IsSmoothDiscrete R X) :
    IsSmoothDiscrete R (TopRep.of (X.ρ.restrict φ)) := by
  -- The stabilizer of `x` for `X.ρ.restrict φ` is the preimage under `φ` of the stabilizer of `x`
  -- for `X.ρ`, by definition of `restrict`, so the openness term typechecks as is.
  exact ⟨hX.discreteTopology, fun x ↦ (hX.stabilizer_isOpen x).preimage hφ⟩

variable (R G)

/-- The dictionary lands in the smooth discrete subcategory: the point stabilizer of `m` is the
preimage of the open set `{m}` under the continuous map `g ↦ g • m`. -/
lemma ofDiscreteModule_isSmoothDiscrete (M : Type w) [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] [SMulCommClass G R M]
    [ContinuousSMul R M] [ContinuousSMul G M] :
    IsSmoothDiscrete R (ofDiscreteModule R G M) := by
  -- The stabilizer of `m` unfolds to `(fun g ↦ g • m) ⁻¹' {m}` by
  -- `ofDiscreteModule_ρ_apply_apply`, so the preimage of the open singleton is the goal.
  exact ⟨‹DiscreteTopology M›, fun (m : M) ↦
    (isOpen_discrete {m}).preimage (f := fun g : G ↦ g • m) (by fun_prop)⟩

end IsSmoothDiscrete

section SmoothOverGroup

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For a discrete object of `TopRep R G`, smoothness is continuity of the action map
`G × X.V → X.V`. -/
lemma isSmoothDiscrete_iff_continuousSMul (X : TopRep R G) [DiscreteTopology X.V] :
    IsSmoothDiscrete R X ↔ ContinuousSMul G X.V := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  simp only [X.coe_stabilizer]
  exact ⟨fun h x ↦ h.stabilizer_isOpen x, fun h ↦ ⟨‹_›, h⟩⟩

/-- The derived action on a smooth discrete object is continuous, so the underlying module of such
an object is a discrete `G`-module in the unbundled classes. -/
lemma IsSmoothDiscrete.continuousSMul {X : TopRep R G} (hX : IsSmoothDiscrete R X) :
    ContinuousSMul G X.V :=
  haveI := hX.discreteTopology
  (isSmoothDiscrete_iff_continuousSMul X).1 hX

end SmoothOverGroup

/-! ### The dictionary on objects and morphisms -/

section Dictionary

variable (R : Type u) [Ring R] [TopologicalSpace R] (G : Type v) [Monoid G]
  (M : Type w) [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M]

variable (N : Type w) [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]
  [DistribMulAction G N] [SMulCommClass G R N] [ContinuousSMul R N]

variable {R G M N}

/-- A `G`-equivariant `R`-linear map of discrete modules as a morphism of `TopRep R G`.
Continuity is automatic, the source being discrete. The body is `@[expose]`d because the exposed
equivalence of categories below, `TauCeti.discreteRepEquivSmoothTopRep`, is built from this
constructor, and its definitional checks unfold it. -/
@[expose] def ofDiscreteModuleMap (f : M →ₗ[R] N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) :
    ofDiscreteModule R G M ⟶ ofDiscreteModule R G N :=
  TopRep.ofHom
    { toContinuousLinearMap := ⟨f, continuous_of_discreteTopology⟩
      isIntertwining' g := by ext m; exact hf g m }

/-- `ofDiscreteModuleMap f hf` acts on underlying modules as `f`. -/
@[simp] lemma ofDiscreteModuleMap_hom_apply (f : M →ₗ[R] N)
    (hf : ∀ (g : G) (m : M), f (g • m) = g • f m) (m : M) :
    (ofDiscreteModuleMap f hf).hom m = f m := (rfl)

/-- The morphism half of the dictionary preserves identities: the identity linear map of a discrete
module becomes the identity morphism of the object it names. -/
@[simp] lemma ofDiscreteModuleMap_id :
    ofDiscreteModuleMap (LinearMap.id (R := R) (M := M)) (fun _ _ ↦ rfl) =
      𝟙 (ofDiscreteModule R G M) :=
  -- Both sides have the identity intertwining map as underlying map: `ofDiscreteModuleMap` is a
  -- `TopRep.ofHom`, and `TopRep.hom_ofHom` and `TopRep.hom_id` hold by `rfl`.
  (rfl)

-- The left-hand side is the composite, which carries both equivariance hypotheses, and the
-- right-hand side derives the equivariance of the composite: a hypothesis occurring on the left
-- only inside a proof is not assigned by unification, and `simp` cannot prove it for symbolic maps.
/-- The morphism half of the dictionary preserves composition: the composite of the morphisms named
by two `G`-equivariant `R`-linear maps is the morphism named by their composite. -/
@[simp] lemma ofDiscreteModuleMap_comp_ofDiscreteModuleMap {P : Type w} [AddCommGroup P]
    [Module R P] [TopologicalSpace P] [DiscreteTopology P] [DistribMulAction G P]
    [SMulCommClass G R P] [ContinuousSMul R P]
    (f : M →ₗ[R] N) (hf : ∀ (g : G) (m : M), f (g • m) = g • f m)
    (f' : N →ₗ[R] P) (hf' : ∀ (g : G) (n : N), f' (g • n) = g • f' n) :
    ofDiscreteModuleMap f hf ≫ ofDiscreteModuleMap f' hf' =
      ofDiscreteModuleMap (f'.comp f) (fun g m ↦ by simp only [LinearMap.comp_apply, hf, hf']) :=
  -- Both sides have underlying map `f' ∘ f`: `ofDiscreteModuleMap` is a `TopRep.ofHom`, and
  -- `TopRep.hom_ofHom` and `TopRep.hom_comp` hold by `rfl`.
  (rfl)

/-- A `G`-equivariant `R`-linear equivalence of discrete modules as an isomorphism of
`TopRep R G`, with `ofDiscreteModuleMap` of the equivalence and of its inverse as the two
directions. The inverse is equivariant by `MulActionHom.inverse`. -/
def ofDiscreteModuleIso (e : M ≃ₗ[R] N) (he : ∀ (g : G) (m : M), e (g • m) = g • e m) :
    ofDiscreteModule R G M ≅ ofDiscreteModule R G N where
  hom := ofDiscreteModuleMap e.toLinearMap he
  inv := ofDiscreteModuleMap e.symm.toLinearMap fun g n ↦ by
    simpa only [MulActionHom.inverse_apply, LinearEquiv.coe_coe] using
      (MulActionHom.inverse (M := G) ⟨e, he⟩ e.symm e.symm_apply_apply e.apply_symm_apply).map_smul
        g n
  hom_inv_id := by simp
  inv_hom_id := by simp

variable (R G M N)

variable {R G M N}

end Dictionary

/-! ### Multiplication by a scalar -/

section SMulMap

variable {R : Type u} {G : Type v} [Monoid G]
  {M : Type w} [AddCommGroup M] [DistribSMul R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [SMulCommClass G R M]

end SMulMap

/-! ### The dictionary on compatible pairs -/

section DictionaryPair

variable {R : Type u} [Ring R] [TopologicalSpace R] {G : Type v} [Group G]
  {H : Type*} [Monoid H]
  {M : Type w} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M]
  {N : Type w} [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]
  [DistribMulAction H N] [SMulCommClass H R N] [ContinuousSMul R N]

/-- The canonical-side coefficient morphism of a **compatible pair**: a monoid homomorphism
`φ : H →* G` together with an `f : M →ₗ[R] N` satisfying `f (φ h • m) = h • f m` becomes a
morphism `TopRep.res φ (ofDiscreteModule R G M) ⟶ ofDiscreteModule R H N`, which is what
`ContinuousCohomology.map` consumes. Continuity of `f` is automatic, the source being discrete.
`TauCeti.ofDiscreteModuleMap` is the case `φ = MonoidHom.id G`, by
`TauCeti.ofDiscreteModulePair_id`. -/
def ofDiscreteModulePair (φ : H →* G) (f : M →ₗ[R] N)
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) :
    TopRep.res φ (ofDiscreteModule R G M) ⟶ ofDiscreteModule R H N :=
  TopRep.ofHom
    { toContinuousLinearMap := ⟨f, continuous_of_discreteTopology (α := M) (β := N)⟩
      isIntertwining' h := by ext m; exact hf h m }

-- `simp` reduces the carrier and the operators of the `abbrev` `TopRep.res φ` in implicit type
-- arguments before it looks a term up, so the `simp` lemmas below that evaluate on it state their
-- left-hand sides through `dsimp% only`, as in #8315.
/-- The compatible pair `ofDiscreteModulePair φ f hf` acts on underlying modules as `f`. -/
@[simp] lemma ofDiscreteModulePair_hom_apply (φ : H →* G) (f : M →ₗ[R] N)
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (m : M) :
    (dsimp% only ((ofDiscreteModulePair φ f hf).hom m)) = f m := (rfl)

/-- **The compatible pair is determined by its underlying map**: any morphism
`TopRep.res φ (ofDiscreteModule R G M) ⟶ ofDiscreteModule R H N` whose underlying function is `f`
*is* the compatible pair, morphisms of `TopRep` being determined by their underlying functions.
This is how a statement phrased with `TauCeti.ofDiscreteModulePair` is specialised to a morphism
presented some other way — as an identity morphism, or as `TauCeti.ofDiscreteModuleMap` — without
its body having to be unfolded at the use site. -/
lemma ofDiscreteModulePair_eq_of_hom_apply (φ : H →* G) (f : M →ₗ[R] N)
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (ψ : TopRep.res φ (ofDiscreteModule R G M) ⟶ ofDiscreteModule R H N)
    (hψ : ∀ m : M, ψ.hom m = f m) :
    ofDiscreteModulePair φ f hf = ψ := by
  ext (m : M); exact (hψ m).symm

/-- The heterogeneous form of `TauCeti.ofDiscreteModulePair_eq_of_hom_apply`: a morphism
`TopRep.res ψ (ofDiscreteModule R G M) ⟶ ofDiscreteModule R H N` whose underlying function is `f`
is heterogeneously equal to the compatible pair along any `φ = ψ`. This compares compatible pairs
whose group homomorphisms agree only propositionally, so that their hom-types differ. -/
lemma ofDiscreteModulePair_heq_of_hom_apply {φ ψ : H →* G} (hφ : φ = ψ) (f : M →ₗ[R] N)
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (g : TopRep.res ψ (ofDiscreteModule R G M) ⟶ ofDiscreteModule R H N)
    (hg : ∀ m : M, g.hom m = f m) :
    ofDiscreteModulePair φ f hf ≍ g := by
  subst hφ
  exact heq_of_eq (ofDiscreteModulePair_eq_of_hom_apply φ f hf g hg)

end DictionaryPair

section DictionaryPairId

variable {R : Type u} [Ring R] [TopologicalSpace R] {G : Type v} [Group G]
  {M : Type w} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M]
  {N : Type w} [AddCommGroup N] [Module R N] [TopologicalSpace N] [DiscreteTopology N]
  [DistribMulAction G N] [SMulCommClass G R N] [ContinuousSMul R N]

end DictionaryPairId

/-! ### The two coefficient categories -/

section CoefficientCategories

variable (R : Type u) [Ring R] [TopologicalSpace R]
  (G : Type v) [Monoid G] [TopologicalSpace G]

/-- The full subcategory of `TopRep R G` on the smooth discrete objects. Its inclusion into
`TopRep R G` is `TauCeti.smoothDiscreteι`. For a topological group `G` it is equivalent to
`TauCeti.DiscreteRep R G` (`TauCeti.discreteRepEquivSmoothTopRep`); for a topological monoid, open
point stabilizers need not make the action continuous, and `TauCeti.toSmoothDiscrete` need not be
essentially surjective. -/
abbrev SmoothDiscreteTopRep : Type _ :=
  ObjectProperty.FullSubcategory (fun X : TopRep.{w} R G ↦ IsSmoothDiscrete R X)

/-- A discrete `G`-module with continuous `G`-action, bundled: the source side of the dictionary
as a category. For a topological group `G` it is equivalent to `TauCeti.SmoothDiscreteTopRep R G`
(`TauCeti.discreteRepEquivSmoothTopRep`). The fields are exactly the instances
`TauCeti.ofDiscreteModule` and `TauCeti.ofDiscreteModule_isSmoothDiscrete` ask for. -/
structure DiscreteRep where
  /-- the underlying module -/
  V : Type w
  /-- the additive group structure on `V` -/
  [addCommGroup : AddCommGroup V]
  /-- the `R`-module structure on `V` -/
  [module : Module R V]
  /-- the topology on `V` -/
  [topologicalSpace : TopologicalSpace V]
  /-- the topology on `V` is discrete -/
  [discreteTopology : DiscreteTopology V]
  /-- the action of `G` on `V` by additive maps -/
  [distribMulAction : DistribMulAction G V]
  /-- the action of `G` commutes with the scalars -/
  [smulCommClass : SMulCommClass G R V]
  /-- scalar multiplication by `R` is continuous -/
  [continuousSMulRing : ContinuousSMul R V]
  /-- the action of `G` is continuous -/
  [continuousSMul : ContinuousSMul G V]

attribute [instance] DiscreteRep.addCommGroup DiscreteRep.module DiscreteRep.topologicalSpace
  DiscreteRep.discreteTopology DiscreteRep.distribMulAction DiscreteRep.smulCommClass
  DiscreteRep.continuousSMulRing DiscreteRep.continuousSMul

variable {R G}

variable (R G)

section Of

variable (M : Type w) [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M] [ContinuousSMul G M]

end Of

end CoefficientCategories

/-! ### Restriction to a subgroup -/

section Restriction

variable (R : Type u) [Ring R] [TopologicalSpace R]
  (G : Type v) [Group G] [TopologicalSpace G] (U : Subgroup G)

end Restriction

/-! ### The equivalence of coefficient categories -/

section CoefficientEquivalence

variable (R : Type u) [Ring R] [TopologicalSpace R]
  (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

end CoefficientEquivalence

/-! ### The smooth discrete subcategory is proper -/

section NotSmooth

end NotSmooth

end TauCeti
