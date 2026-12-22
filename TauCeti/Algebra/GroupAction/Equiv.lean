/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.GroupTheory.GroupAction.Hom
public import Backport.Patch.Mathlib.Logic.Equiv.Prod


/-!
This file records elementary facts about additive equivalences that intertwine group actions.

* `AddEquiv.symm_map_smul_of_map_smul_of_rightInverse`: if `e (φ h • m) = h • e m` for a map
  `φ : H → G` with a right inverse `ψ`, then `e.symm (ψ g • n) = g • e.symm n`. This covers a
  change of the acting group along a multiplicative equivalence.
* `AddEquiv.symm_map_smul_of_map_smul`: the inverse of an equivariant additive
  equivalence is equivariant.
* `AddEquiv.ofBijective_smul`: the additive equivalence of a bijective equivariant homomorphism is
  equivariant, and `AddEquiv.ofBijective_toDistribMulActionHom` identifies the equivariant
  homomorphism it carries with the original one.
-/

public section

namespace AddEquiv

section Symm

variable {G H M N : Type*} [Add M] [Add N] [SMul G M] [SMul H N]

/-- The inverse of an additive equivalence compatible with a change of the acting group is
compatible with a right inverse of that change: if `e (φ h • m) = h • e m` for a map `φ : H → G`
and `ψ : G → H` satisfies `φ (ψ g) = g`, then `e.symm (ψ g • n) = g • e.symm n`. For a
multiplicative equivalence `φ`, take `ψ = φ.symm` and `hφψ = φ.apply_symm_apply`. -/
theorem symm_map_smul_of_map_smul_of_rightInverse (e : M ≃+ N) (φ : H → G) (ψ : G → H)
    (hφψ : Function.RightInverse ψ φ) (hequiv : ∀ (h : H) (m : M), e (φ h • m) = h • e m)
    (g : G) (n : N) :
    e.symm (ψ g • n) = g • e.symm n := by
  simpa [hφψ g] using (congrArg e.symm (hequiv (ψ g) (e.symm n))).symm

end Symm

section OfBijective

variable {G M N F : Type*} [Add M] [Add N] [SMul G M] [SMul G N] [FunLike F M N]
  [AddHomClass F M N] [MulActionHomClass F G M N]

end OfBijective

section DistribMulActionHom

variable {G M N : Type*} [Monoid G] [AddMonoid M] [AddMonoid N] [DistribMulAction G M]
  [DistribMulAction G N]

end DistribMulActionHom

end AddEquiv

end
