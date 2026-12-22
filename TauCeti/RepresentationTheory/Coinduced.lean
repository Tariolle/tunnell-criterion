/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Stabilizer
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.CategoryTheory.Skeletal
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Rep.Res
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.OfMulAction
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.GroupTheory.GroupAction.PiTransport
public import TauCeti.Topology.Algebra.Group.LocallyConstant
public import Backport.Patch.Mathlib.RepresentationTheory.Invariants
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Coinduction along a subgroup preserves short exact sequences of representations. Unlike
coinduction along an arbitrary homomorphism, subgroup coinduction preserves epimorphisms;
together with its right adjoint structure this gives exactness, without a finite-index
assumption. This allows connecting maps to be compared through Shapiro's isomorphism.

On the module side, coinduction along a monoid homomorphism `φ : H →* G` is coextension of
scalars along `MonoidAlgebra.mapDomainRingHom k φ : k[H] →+* k[G]`: the `k[G]`-module
`Hom_{k[H]}(k[G], V)` of Mathlib's `ModuleCat.coextendScalars` is isomorphic to the module of
Mathlib's coinduced representation `Representation.coind φ ρ`, by evaluation at the
monoid elements (`Representation.coextendScalarsEquivCoind`). This transports statements about
coextension of scalars on module categories, such as its action on Grothendieck groups of group
algebras, to coinduced and induced representations.

If a representation `B` of `G` decomposes as a product whose factors `G` permutes transitively,
the map from `B` to the representation coinduced from the stabilizer of one factor, adjoint to the
projection to that factor, is bijective (`TauCeti.resCoindToHom_bijective_of_transport`). This
identifies the units of a semi-local algebra `K_v ⊗[K] L ≃ ∏_{w ∣ v} L_w` with a representation
coinduced from a decomposition group.

Mathlib's coinduced action is evaluated by `Representation.coind_apply_coe_apply`:
`(h • f) h₁ = f (h₁ * h)`. Coinduction along an open map whose image has finite index preserves
representations with open kernel (`Representation.isOpen_ker_coind`): the kernel of the
coinduced action contains the open set of `x` with `t x t⁻¹ ∈ φ(ker ρ)` for `t` in a finite set of
coset representatives. The stabilizer of a coinduced function is its right-translation
stabilizer `TauCeti.rightTranslationStabilizer` (`Representation.stabilizer_coind_eq`).

`Representation.coindSupport` gives the support modulo a subgroup in the ordinary coset space.
The action on this support is described by `Representation.coindSupport_coind_apply` using
Mathlib's left action on cosets.

* K. S. Brown, *Cohomology of Groups*, Chapter III, §6 and §9.
-/

public section

open CategoryTheory

namespace Rep

universe u v w t

variable {R : Type u} [CommRing R]

variable {G : Type v} [Group G]

end Rep

namespace Representation

section Apply

variable {k G H V : Type*} [Semiring k] [Monoid G] [Monoid H] [AddCommMonoid V] [Module k V]

-- Not `@[simp]`: simp first unfolds the action `coind φ ρ h` through `Representation.coind_apply`,
-- so the left-hand side is not in simp-normal form (`simpNF`).
/-- The coinduced action translates the argument of a function: `(h • f) h₁ = f (h₁ * h)`. -/
theorem coind_apply_coe_apply (φ : G →* H) (ρ : Representation k G V) (f : coindV φ ρ)
    (h h₁ : H) : ((coind φ ρ h) f).val h₁ = f.val (h₁ * h) :=
  rfl

end Apply

section Support

open Function

variable {A G V : Type*} [Semiring A] [Group G] [AddCommMonoid V] [Module A V]
  {H : Subgroup G} {σ : Representation A H V}

end Support

section OpenKernel

variable {k G H V : Type*} [Semiring k] [Group G] [Group H] [AddCommMonoid V] [Module k V]
  [TopologicalSpace G] [TopologicalSpace H] [SeparatelyContinuousMul H]

end OpenKernel

section WeightSpace

variable {k G H V : Type*} [CommSemiring k] [Monoid G] [Group H] [AddCommMonoid V] [Module k V]
  {φ : G →* H} {ρ : Representation k G V}

end WeightSpace

section Stabilizer

variable {k G H V : Type*} [Semiring k] [Monoid G] [Group H] [AddCommMonoid V] [Module k V]
  {φ : G →* H} {ρ : Representation k G V}

end Stabilizer

open scoped MonoidAlgebra

universe u v w

-- The carrier `V` lives in `Type (max u v)`, the universe of `k[G]`, as Mathlib's `Rep.coindIso`
-- requires.
variable {k : Type u} {H : Type w} {G : Type v} [CommRing k] [Monoid H] [Monoid G] (φ : H →* G)
  {V : Type (max u v)} [AddCommGroup V] [Module k V] (ρ : Representation k H V)

-- The explicit source type selects the restricted `k[H]`-action, so `x` is `k[H]`-linear.

end Representation

namespace TauCeti

variable {G P ι : Type*} [Group G] [MulAction G P] {p : ι → P} {M : ι → Type*}
  (T : ∀ (g : G) {i j : ι}, p j = g • p i → M i ≃ M j) {w : ι}

/-- **Coinduction from a stabilizer.** Let `B` be a representation of `G` that decomposes as a
product `∏_{i : ι} M i` on which `g` carries the factor at `i` to the factor at `j` along
`T g : M i ≃ M j` whenever `p j = g • p i`, and let `A` be a representation of the stabilizer of
`p w` whose underlying type is identified with `M w` compatibly with a morphism `f : B ⟶ A` that is
the projection to the factor at `w`. If `G` permutes the factors transitively and every element
of `G` carries some factor to `w`, then the map `B ⟶ Coind A` adjoint to `f` is bijective. The
composition of the transport maps and the stabilizer action on `A` are then forced by `e`. -/
theorem resCoindToHom_bijective_of_transport {k : Type*} [CommRing k] {B : Rep k G}
    {A : Rep k (MulAction.stabilizer G (p w))}
    (f : Rep.res (MulAction.stabilizer G (p w)).subtype B ⟶ A) (e : B ≃ ∀ i, M i)
    (he : ∀ (g : G) (x : B) {i j : ι} (h : p j = g • p i), e (B.ρ g x) j = T g h (e x i))
    (eA : A ≃ M w) (hf : ∀ x, eA (f.hom x) = e x w)
    (htrans : ∀ i, ∃ g : G, p w = g • p i) (hsurj : ∀ g : G, ∃ i, p w = g • p i) :
    Function.Bijective (Rep.resCoindToHom _ B A f).hom := by
  classical
  -- every element of a factor is a component of some element of `B`
  have hcomp : ∀ (i : ι) (a : M i), ∃ x : B, e x i = a := fun i a ↦
    ⟨e.symm (Function.update (e 0) i a), by simp⟩
  have hT : ∀ (g g' : G) {i j k : ι} (h : p j = g • p i) (h' : p k = g' • p j) (a : M i),
      T g' h' (T g h a) = T (g' * g) (by rw [h', h, mul_smul]) a := by
    intro g g' i j k h h' a
    obtain ⟨x, rfl⟩ := hcomp i a
    rw [← he g x h, ← he g' _ h', ← he (g' * g) x _, map_mul]
    rfl
  have hA : ∀ (d : MulAction.stabilizer G (p w)) (a : A),
      eA (A.ρ d a) = T d (MulAction.mem_stabilizer_iff.mp d.property).symm (eA a) := by
    intro d a
    obtain ⟨x, hx⟩ := hcomp w (eA a)
    obtain rfl : f.hom x = a := eA.injective ((hf x).trans hx)
    have := Rep.hom_comm_apply f d x
    simp only [Rep.res_obj_ρ] at this
    rw [← this, hf, hf, MonoidHom.comp_apply, Subgroup.subtype_apply,
      he d.val x (MulAction.mem_stabilizer_iff.mp d.property).symm]
  refine ⟨fun x x' h ↦ e.eq_of_forall_transport_component_eq T he htrans fun g ↦ ?_,
    fun F ↦ ?_⟩
  · rw [← hf, ← hf]
    exact congrArg (fun F ↦ eA (F.val g)) h
  obtain ⟨x, hx⟩ := e.exists_forall_transport_component_eq T he hT htrans hsurj
    (fun g ↦ eA (F.val g)) fun d hd g ↦ by
      have hF := F.property ⟨d, MulAction.mem_stabilizer_iff.mpr hd.symm⟩ g
      simp only [Subgroup.subtype_apply] at hF
      rw [hF, hA]
  exact ⟨x, Subtype.ext <| funext fun g ↦ eA.injective <| (hf _).trans (hx g)⟩

end TauCeti
