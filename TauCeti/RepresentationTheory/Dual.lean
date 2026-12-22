/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.RepresentationTheory.Invariants
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.PicardGroup
public import Backport.Patch.Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Backport.Patch.Mathlib.CategoryTheory.Action.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
The inverse automorphism of the dual representation is the transpose of the original
representation's automorphism.

The dual `ρ.dual` of a representation acts on functionals by `ψ ↦ ψ ∘ ρ g⁻¹`, so a functional
invariant for it is exactly one that the action of `G` on the space leaves unchanged:
`ψ (ρ g u) = ψ u`.  That characterization of membership in `ρ.dual.invariants` is all a
construction out of an invariant functional, or of one, ever needs.

The invariant functionals are exactly the functionals killing the coinvariant kernel, so over a
field and in finite dimensions they are the `k`-dual of the coinvariants `V ⧸ ⟨ρ g v - v⟩`;
in particular there are as many of them as the dimension of the coinvariants, for every group.

Counting those invariants against `ρ.invariants` needs only an invertible `|G|`. An invariant
functional factors through the averaging projection onto `ρ.invariants`, and every functional on
`ρ.invariants` extends through it, so the invariant functionals are the `k`-dual of
`ρ.invariants`: the dual has as many invariants as the representation itself.

For a one-dimensional representation the dual is the inverse character: `Dual V ⊗ V` is the trivial
line.

If `g` fixes pointwise the hyperplane `ker ℓ` cut out by a linear form `ℓ`, then `ρ.dual g` moves
every linear form by a multiple of `ℓ`, and conversely. This is the divisibility behind the
divided-difference operator of a pseudoreflection.

Applied to `Dual X ⊗ Y`, whose invariants are the intertwiners `X → Y` and whose dual is
`Dual Y ⊗ X`, this counts intertwiners in both directions alike. The invariant bilinear forms of `ρ`
are the intertwiners into `ρ.dual`, so counting them is counting invariants of a dual.

* `TauCeti.Representation.mem_invariants_dual_iff`: a functional is invariant for `ρ.dual` exactly
  when the action of `G` leaves it unchanged, with
  `TauCeti.Representation.apply_of_mem_invariants_dual` the elimination direction.
* `Representation.dualAnnihilator_coinvariantsKer`,
  `Representation.finrank_coinvariants_eq_finrank_invariants_dual`: the invariant
  functionals are the annihilator of the coinvariant kernel, so **the coinvariants have as many
  dimensions as the dual has invariants**, for any group.
* `TauCeti.Representation.finrank_invariants_dual`: **the dual of a representation has as many
  invariants as the representation** whenever `|G|` is invertible in `k`.
* `Representation.dualInvariantsEquivOfProjection`: a projection onto the fixed space identifies
  invariant functionals with its dual when precomposition by the action preserves the projection
  and precomposition by the projection preserves every invariant functional.
* `Representation.sub_dual_apply_mem_span_singleton`: if `g` fixes the hyperplane `ker ℓ`
  pointwise, then `ρ.dual g` moves every linear form by a multiple of `ℓ`; by
  `Representation.forall_sub_dual_apply_mem_span_singleton_iff`, this characterizes the elements
  fixing `ker ℓ` pointwise.
* `Representation.dual_comp`: restricting along a group homomorphism commutes with taking duals.
* `Representation.dual_apply_eq_one_iff`: over a field, `g` acts trivially on the dual exactly
  when it acts trivially on the space, so `Representation.dual_injective_iff`: the dual is
  faithful exactly when the representation is.
* `Representation.dualTprodEquivDualDualTprod`: `Dual W ⊗ V` is the dual of `Dual V ⊗ W` as
  representations.
* `Representation.dualTprodEquivTrivial`: for an invertible module `V`, such as a line, the
  contraction `Dual V ⊗ V → k` is an equivalence onto the trivial representation.
* `FDRep.finrank_invariants_dual_tprod`: the intertwiners `X → Y` are as many as the invariants
  of `Dual X ⊗ Y`.
* `FDRep.finrank_hom_comm`: when `|G|` is invertible in `k`, there are as many
  intertwiners `X → Y` as `Y → X`.
-/

public section

namespace Representation

section Field

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
variable (ρ : Representation K G V) {g : G} {ℓ : Module.Dual K V}

end Field

end Representation

namespace TauCeti

open Module (finrank)

namespace Representation

/-! ### Invariant functionals -/

section Group

variable {k G V : Type*} [CommRing k] [Group G] [AddCommMonoid V] [Module k V]

end Group

/-! ### Counting the invariants of a dual -/

section Averaging

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

end Averaging

section Projection

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) {p : V →ₗ[k] V} (hp : LinearMap.IsProj ρ.invariants p)
  (hact : ∀ g v, p (ρ g v) = p v) (hdual : ∀ ψ ∈ ρ.dual.invariants, ∀ v, ψ (p v) = ψ v)

end Projection

section Finite

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
variable [Invertible (Nat.card G : k)]

end Finite

end Representation

end TauCeti

/-! ### Coinvariants and invariant functionals -/

namespace Representation

open Module (finrank)

section CommRing

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

end CommRing

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

end Representation

/-! ### Intertwiners in both directions -/

namespace Representation

variable {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]

end Representation

/-! ### The dual of a line -/

namespace Representation

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  [Module.Invertible k V]

end Representation

namespace FDRep

open CategoryTheory Module

universe u

variable {k G : Type u} [Field k] [Group G]

end FDRep
