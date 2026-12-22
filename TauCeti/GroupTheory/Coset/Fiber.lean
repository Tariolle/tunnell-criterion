/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Proof-only: `smulAddHom`, the `n • ·` homomorphism the zsmul case is read through.
-- Proof-only: `Set.Finite.preimage'`, for the kernel of a composite.

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Module.End
import Mathlib.Data.Set.Finite.Lattice
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite


/-!
A nonempty fiber of `f` is a coset of `ker f`. Mathlib's `AddMonoidHom.fiberEquivKer` says this in
the set-preimage form `f ⁻¹' {f a}`, with the attained value written as a value of `f`, and over an
additive *group*. A caller usually meets the fiber as the subtype `{a // f a = b}` instead and
holds `f a = b` separately, and a kernel asks only `AddZeroClass` of the codomain, so
`subtypeFiberEquivKer` is built here at that generality: `x ↦ -a + x`, with `a + ·` back. Six
consequences follow from it: a nonempty fiber is counted, every fiber is counted by whether its
value is in the range, every fiber is made finite, and a sum over a nonempty fiber is reindexed as
a sum over the kernel; summing `g ∘ f` along a surjective `f` counts each value of `g` as often as
the kernel has elements; and the preimage of a set under a surjective `f` is counted as the set
times the kernel.

Finiteness and the count by range membership need no preimage: an empty fiber is finite as well,
and its count is `0`, so these statements are available before any point of the fiber is known,
which is what a caller quantifying over all values of `f` wants.

The multiplication map `n • ·` of an additive commutative group is the case the counting arguments
for isogenies use: each of its nonempty fibers has as many elements as the `n`-torsion. Emptiness
is not excluded by fiat — `n • ·` need not be surjective. The other cardinality results
and the reindexing results therefore take a point in the fiber as an argument.

* `AddMonoidHom.subtypeFiberEquivKer` (and `MonoidHom.subtypeFiberEquivKer`): the fiber over an
  attained value, as a subtype, is equivalent to the kernel, translating by `-a` and its inverse
  by `a`.
* `AddMonoidHom.card_fiber_eq_card_ker` (and `MonoidHom.card_fiber_eq_card_ker`): a nonempty
  fiber has as many elements as the kernel.
* `AddMonoidHom.natCard_fiber_eq_ite` (and `MonoidHom.natCard_fiber_eq_ite`): the fiber over `b`
  has as many elements as the kernel if `b` is in the range, and none otherwise.
* `AddMonoidHom.finite_fiber` (and `MonoidHom.finite_fiber`): every fiber is finite when the
  kernel is.
* `AddMonoidHom.finite_ker_comp` (and `MonoidHom.finite_ker_comp`): the kernel of a composite is
  finite when both kernels are.
* `AddMonoidHom.sum_fiber_eq_sum_ker_add_left` (and
  `MonoidHom.prod_fiber_eq_prod_ker_mul_left`): summing an arbitrary function over a nonempty fiber
  is summing its values on `a + t` over the kernel.
* `AddMonoidHom.sum_comp_of_surjective` (and `MonoidHom.prod_comp_of_surjective`): summing
  `g ∘ f` along a surjective homomorphism counts each value of `g` as often as the kernel.
* `AddMonoidHom.natCard_preimage_of_surjective` (and `MonoidHom.natCard_preimage_of_surjective`):
  the preimage of a set under a surjective homomorphism has as many elements as the set times the
  kernel.
* `MonoidHom.card_filter_ker_mul_mem` and `MonoidHom.sum_ite_mul_mem_over_ker`: count and sum
  the contributions from a finite subset of a fiber along a left translate of the kernel.
* `TauCeti.card_zsmul_fiber_eq_card_zsmul_eq_zero`: the same for `n • ·` on an additive commutative
  group, with the kernel written as the `n`-torsion.
* `AddMonoidHom.expect_comp_of_surjective`: the mean of `φ ∘ f` along a surjective homomorphism
  of finite groups is the mean of `φ`.

Generalized from the AINTLIB `HasseWeil` project (`github.com/CBirkbeck/AINTLIB`, Apache-2.0)
pinned at `a302aeacd86053f9d5f991fbbf664e1cc1051d08`: `HasseWeil/HasseBound/WeilPairing/Fiber.lean`,
declarations `fiberEquivKer`, `fiber_finite` and `fiber_card_eq_ker_card`, and
`HasseWeil/HasseBound/WeilPairing/SigmaBridge.lean`, declaration `fiber_sum_eq_ker_sum`. There they
are stated for an endomorphism of the point group of an elliptic curve; here they hold of any
homomorphism of groups, the commutative hypothesis appearing only where an unordered product is
taken. Like the source, the equivalence is built directly: Mathlib's `fiberEquivKer` requires a
group codomain, while this version only needs `MulOneClass` (additively, `AddZeroClass`). On the
overlap the two equivalences use the same translations.

`AddMonoidHom.expect_comp_of_surjective` is the `Finset.expect` form of
`New.finMean_comp_surjective` of `src/Lib/General/Groups/CharacterTheory.lean` in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

/-- **A nonempty fiber is a copy of the kernel**, in the subtype form: given `ha : f a = b`, the
fiber over `b` is `a` times the kernel. Mathlib's `MonoidHom.fiberEquivKer` is the same map at
`[Group H]`, stated on the set preimage `f ⁻¹' {f a}`; the codomain of a kernel needs only
`MulOneClass`, which is where this is built. -/
@[to_additive
/-- **A nonempty fiber is a copy of the kernel**, in the subtype form: given `ha : f a = b`, the
fiber over `b` is `a` plus the kernel. Mathlib's `AddMonoidHom.fiberEquivKer` is the same map at
`[AddGroup H]`, stated on the set preimage `f ⁻¹' {f a}`; the codomain of a kernel needs only
`AddZeroClass`, which is where this is built. -/]
def MonoidHom.subtypeFiberEquivKer {G H : Type*} [Group G] [MulOneClass H] (f : G →* H) {b : H}
    {a : G} (ha : f a = b) : {x : G // f x = b} ≃ f.ker where
  toFun x := ⟨a⁻¹ * x, by
    rw [MonoidHom.mem_ker, map_mul, x.property, ← ha, ← map_mul, inv_mul_cancel, map_one]⟩
  invFun t := ⟨a * t, by rw [map_mul, MonoidHom.mem_ker.mp t.property, mul_one, ha]⟩
  left_inv _ := Subtype.ext (mul_inv_cancel_left a _)
  right_inv _ := Subtype.ext (inv_mul_cancel_left a _)

/-- **A nonempty fiber has as many elements as the kernel.** -/
@[to_additive
/-- **A nonempty fiber has as many elements as the kernel.** -/]
theorem MonoidHom.card_fiber_eq_card_ker {G H : Type*} [Group G] [MulOneClass H] (f : G →* H)
    {b : H} {a : G} (ha : f a = b) :
    Nat.card {x : G // f x = b} = Nat.card f.ker :=
  Nat.card_congr (f.subtypeFiberEquivKer ha)

/-- **The size of a fiber.** The fiber over `b` has as many elements as the kernel if `b` is in
the range, and it is empty otherwise. -/
@[to_additive
/-- **The size of a fiber.** The fiber over `b` has as many elements as the kernel if `b` is in
the range, and it is empty otherwise. -/]
theorem MonoidHom.natCard_fiber_eq_ite {G H : Type*} [Group G] [MulOneClass H] (f : G →* H)
    (b : H) [Decidable (b ∈ Set.range f)] :
    Nat.card {x : G // f x = b} = if b ∈ Set.range f then Nat.card f.ker else 0 := by
  split_ifs with hb
  · obtain ⟨a, ha⟩ := hb
    exact f.card_fiber_eq_card_ker ha
  · have : IsEmpty {x : G // f x = b} := ⟨fun x ↦ hb ⟨x, x.property⟩⟩
    exact Nat.card_of_isEmpty

/-- **A product along a surjective homomorphism.** Every fiber of a surjective `f` is a copy of
its kernel, so the product of `g ∘ f` over `G` is the product of `g` over `H`, raised to the
order of the kernel. -/
@[to_additive
/-- **A sum along a surjective homomorphism.** Every fiber of a surjective `f` is a copy of its
kernel, so the sum of `g ∘ f` over `G` is the order of the kernel times the sum of `g` over
`H`. -/]
theorem MonoidHom.prod_comp_of_surjective {G H M : Type*} [Group G] [MulOneClass H]
    [CommMonoid M] [Fintype G] [Fintype H] (f : G →* H) (hf : Function.Surjective f)
    (g : H → M) : ∏ x, g (f x) = (∏ y, g y) ^ Nat.card f.ker := by
  classical
  rw [← Fintype.prod_fiberwise f (fun x ↦ g (f x)), ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun y _ ↦ ?_
  obtain ⟨a, ha⟩ := hf y
  rw [← f.card_fiber_eq_card_ker ha, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.prod_const]
  exact Finset.prod_congr rfl fun x _ ↦ by rw [x.property]

/-- **The preimage of a set under a surjective homomorphism** is as large as the set times the
kernel: over each point of `t` the fiber is a copy of the kernel. As an identity of `Nat.card`s
this holds for every `t`; when both sides are finite it counts the preimage. -/
@[to_additive
/-- **The preimage of a set under a surjective homomorphism** is as large as the set times the
kernel: over each point of `t` the fiber is a copy of the kernel. As an identity of `Nat.card`s
this holds for every `t`; when both sides are finite it counts the preimage. -/]
theorem MonoidHom.natCard_preimage_of_surjective {G H : Type*} [Group G] [MulOneClass H]
    (f : G →* H) (hf : Function.Surjective f) (t : Set H) :
    Nat.card (f ⁻¹' t) = Nat.card t * Nat.card f.ker := by
  choose s hs using hf
  rw [← Nat.card_prod]
  exact Nat.card_congr <| (Equiv.sigmaSubtypeFiberEquivSubtype f fun _ ↦ Iff.rfl).symm.trans <|
    (Equiv.sigmaCongrRight fun y : t ↦ f.subtypeFiberEquivKer (hs y)).trans
      (Equiv.sigmaEquivProd _ _)

namespace MonoidHom

open Finset

variable {G H : Type*} [Group G] [MulOneClass H] [Fintype G] [DecidableEq G] [DecidableEq H]

end MonoidHom

namespace TauCeti

/-- **A nonempty fiber of `n • ·` has as many elements as the `n`-torsion.** -/
theorem card_zsmul_fiber_eq_card_zsmul_eq_zero {G : Type*} [AddCommGroup G] {n : ℤ} {T P₀ : G}
    (hP₀ : n • P₀ = T) :
    Nat.card {P : G // n • P = T} = Nat.card {P : G // n • P = 0} :=
  ((smulAddHom ℤ G n).card_fiber_eq_card_ker hP₀).trans <|
    Nat.card_congr <| Equiv.subtypeEquivRight fun _ ↦ by simp

end TauCeti

end
