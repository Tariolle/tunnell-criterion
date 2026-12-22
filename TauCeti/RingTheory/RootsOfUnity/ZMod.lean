/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.GroupTheory.OrderOfElement
public import Backport.Patch.Mathlib.Data.EReal.Basic
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
A primitive `k`-th root of unity in a commutative monoid generates the group `μ_k` of all `k`-th
roots of unity as soon as that group is cyclic (as it is over any domain), so `μ_k` has exactly `k`
elements and Mathlib's `zmodAddEquivOfGenerator` identifies `ℤ/k` with the whole of `μ_k`.

Mathlib has `IsPrimitiveRoot.zmodEquivZPowers`, which identifies `ℤ/k` with the powers of a
primitive root in a commutative ring, and proves that the powers exhaust `μ_k` over a domain
(`IsPrimitiveRoot.zpowers_eq`), but not the composite, which is what a consumer phrased in terms of
`μ_k` rather than a chosen generator needs.

Independently of any primitive root, `μ_k` of any commutative monoid is killed by `k`, so written
additively it is a `ZMod k`-module.

Conversely, `ℤ/n` written multiplicatively is itself a group of `n`-th roots of unity: `ofAdd 1` is
a primitive `n`-th root of unity, and the group is cyclic, so `Multiplicative (ZMod n)` has enough
`n`-th roots of unity in the sense of Mathlib's duality theory for finite abelian groups. This is
what lets that theory serve the groups killed by `n`, whose characters with values in `ℤ/n` are
their additive homomorphisms to `ZMod n`.

* `TauCeti.nsmul_additive_rootsOfUnity_eq_zero`: `k` kills `μ_k`, written additively, so that it
  is a `ZMod k`-module.
* `TauCeti.ZMod.isPrimitiveRoot_ofAdd_one`: `ofAdd 1` is a primitive `n`-th root of unity in
  `Multiplicative (ZMod n)`.
* `TauCeti.instHasEnoughRootsOfUnityMultiplicativeZMod`: `Multiplicative (ZMod n)` has enough
  `n`-th roots of unity.
* `TauCeti.hasEnoughRootsOfUnity_multiplicative_zmod_exponent`: `Multiplicative (ZMod n)` has
  enough `e`-th roots of unity for the exponent `e` of any additive monoid killed by `n`.
* `HasEnoughRootsOfUnity.two_of_two_lt`: above level two, enough roots of unity for the exponent
  of `(ℤ/n)ˣ` include the square roots of unity.
* `HasEnoughRootsOfUnity.neZero_two_of_two_lt`: hence `2 ≠ 0` in such a domain.
* `IsPrimitiveRoot.natCard_rootsOfUnity_of_isCyclic`: a cyclic `μ_k` containing a primitive `k`-th
  root has `k` elements.
* `IsPrimitiveRoot.zpowers_eq_of_isCyclic`: a primitive `k`-th root generates `μ_k` once `μ_k` is
  cyclic.
* `IsPrimitiveRoot.zmodEquivRootsOfUnity`: `ℤ/k ≃+ Additive (μ_k)`, given a primitive `k`-th root
  and a cyclic `μ_k`.
* `IsPrimitiveRoot.coe_zmodEquivRootsOfUnity_apply_intCast` and
  `IsPrimitiveRoot.coe_zmodEquivRootsOfUnity_apply_natCast`: it sends `i` to `ζ ^ i`.
* `IsPrimitiveRoot.zmodEquivRootsOfUnity_symm_apply_zpow` and
  `IsPrimitiveRoot.zmodEquivRootsOfUnity_symm_apply_pow`: its inverse sends `ζ ^ i` back to `i`.

`IsPrimitiveRoot.zmodEquivRootsOfUnity` is ported from AINTLIB (`github.com/CBirkbeck/AINTLIB`,
Apache-2.0) @ `a302aeacd86053f9d5f991fbbf664e1cc1051d08`, source file
`projects/HasseWeil/HasseWeil/HasseBound/WeilPairing/RootsOfUnity.lean`, declaration
`rootsOfUnity_addEquiv_zmod`. Three changes: the direction is reversed to start from `ZMod k`, so
that it reads like `IsPrimitiveRoot.zmodEquivZPowers` which it extends; the base is generalised from
a field to any commutative monoid whose `k`-th roots of unity form a cyclic group, which is all
`zpowers_eq_of_isCyclic` asks for; and the four characterising lemmas below — the equivalence and
its inverse, each at an integer and at a natural exponent — are added, none of which the source
has. The remaining declarations of this file — `natCard_rootsOfUnity_of_isCyclic`,
`zpowers_eq_of_isCyclic`, the `ZMod k`-module structure on `μ_k` written additively, the roots
of unity of `Multiplicative (ZMod n)` and the square roots of unity attached to `(ℤ/n)ˣ` — have no
counterpart in that source.
-/

public section

namespace TauCeti

variable {M : Type*} [CommMonoid M] (k : ℕ)

/-- **`μ_k` is killed by `k`**: written additively, `ζ ^ k = 1` reads `k • ζ = 0`. -/
@[simp]
theorem nsmul_additive_rootsOfUnity_eq_zero (x : Additive (rootsOfUnity k M)) : k • x = 0 :=
  Additive.toMul.injective <| Subtype.ext <| by
    simpa [toMul_nsmul] using (mem_rootsOfUnity k _).1 x.toMul.property

/-- `μ_k`, written additively, is a `ZMod k`-module, being killed by `k`. -/
instance instModuleZModAdditiveRootsOfUnity : Module (ZMod k) (Additive (rootsOfUnity k M)) :=
  AddCommGroup.zmodModule (nsmul_additive_rootsOfUnity_eq_zero k)

namespace ZMod

end ZMod

end TauCeti

namespace HasEnoughRootsOfUnity

variable {n : ℕ}

end HasEnoughRootsOfUnity

namespace IsPrimitiveRoot

variable {M : Type*} [CommMonoid M] {k : ℕ} [NeZero k] [IsCyclic (rootsOfUnity k M)] {ζ : Mˣ}

end IsPrimitiveRoot

end
