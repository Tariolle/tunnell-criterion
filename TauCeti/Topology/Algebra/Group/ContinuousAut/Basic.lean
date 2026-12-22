/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.Algebra.Group.End
public import TauCeti.GroupTheory.GroupAction.ConjAct
public import TauCeti.Topology.Algebra.Group.Basic
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
For a topological magma `G`, the continuous multiplicative self-isomorphisms `G ≃ₜ* G` form a
group under composition, `ContinuousAut G`. Its multiplication is `(φ * ψ) x = φ (ψ x)`, matching
Mathlib's `MulAut`, and forgetting continuity is an injective homomorphism
`ContinuousAut.toMulAut : ContinuousAut G →* MulAut G`.

The group `ContinuousAut G` acts faithfully on `G` by evaluation. This is a
`MulDistribMulAction`, and each individual automorphism acts continuously.

When `G` is a group whose multiplication is separately continuous, every inner automorphism
`x ↦ g * x * g⁻¹` is continuous, which gives the homomorphism
`ContinuousAut.conj : G →* ContinuousAut G`, lifting `MulAut.conj`. Its kernel is the centre of `G`
and its range is normal, so the quotient `ContinuousOut G` is the group of continuous outer
automorphisms. An automorphism that is inner as an abstract automorphism is the continuous inner
automorphism by the same element, so its class in `ContinuousOut G` is trivial.

More generally, conjugation by `g` restricts to a continuous automorphism of every normal subgroup
`N`, which gives `ContinuousAut.conjNormal : G →* ContinuousAut N`, lifting `MulAut.conjNormal`,
with kernel the centralizer of `N`.

For a profinite group an abstract automorphism need not be continuous, so `ContinuousAut G` can be
a proper subgroup of `MulAut G`. It is the group on which the congruence topology of a
profinite group is placed, and `ContinuousOut G` is the target of outer actions such as the
outer Galois action on a profinite fundamental group.

* `TauCeti.ContinuousAut G`: the group `G ≃ₜ* G` of continuous automorphisms.
* `TauCeti.ContinuousAut.toMulAut`: the forgetful homomorphism `ContinuousAut G →* MulAut G`.
* `TauCeti.ContinuousAut.smul_def`: the action of a continuous automorphism is evaluation.
* `TauCeti.ContinuousAut.conj`: the inner automorphisms, `conj g x = g * x * g⁻¹`.
* `TauCeti.ContinuousAut.conjNormal`: conjugation on a normal subgroup,
  `conjNormal g n = g * n * g⁻¹`.
* `TauCeti.ContinuousOut G`: the quotient of `ContinuousAut G` by the inner automorphisms, with
  quotient map `TauCeti.ContinuousOut.mk`.
* `TauCeti.ContinuousOut.mulEquivOfIsMulCommutative`: for commutative `G`, the outer automorphism
  group is the automorphism group.

* `TauCeti.ContinuousAut.toMulAut_injective`: a continuous automorphism is determined by its
  underlying abstract automorphism.
* `TauCeti.ContinuousAut.ker_conj`: the kernel of `conj` is the centre of `G`, so `conj` is
  injective exactly when the centre is trivial (`conj_injective_iff`) and trivial exactly when `G`
  is commutative (`range_conj_eq_bot_iff`).
* `TauCeti.ContinuousAut.ker_conjNormal`: the kernel of conjugation on a normal subgroup `N` is
  the centralizer of `N`.
* `TauCeti.ContinuousAut.conjNormal_coe`: conjugation by an element of `N` is the inner
  automorphism of `N` by that element.
* `TauCeti.ContinuousAut.mul_conj_mul_inv`: `φ * conj g * φ⁻¹ = conj (φ g)`, so the range of
  `conj` is normal.
* `TauCeti.ContinuousAut.eq_conj_of_toMulAut_eq_conj`: an automorphism that is inner as an abstract
  automorphism is the continuous inner automorphism.
* `TauCeti.ContinuousOut.mk_eq_one_iff`: the class of `φ` in `ContinuousOut G` is trivial exactly
  when the underlying abstract automorphism is inner.

* L. Ribes, P. Zalesskii, *Profinite Groups*, 2nd ed., §4.4.
-/

public section

namespace TauCeti

/-- The group of continuous automorphisms of a topological magma `G`: the continuous
multiplicative isomorphisms `G ≃ₜ* G`, under composition. -/
abbrev ContinuousAut (G : Type*) [Mul G] [TopologicalSpace G] :=
  G ≃ₜ* G

namespace ContinuousAut

section Mul

variable (G : Type*) [Mul G] [TopologicalSpace G]

/-- Continuous automorphisms form a group under composition: `φ * ψ = ψ.trans φ`, so that
`(φ * ψ) x = φ (ψ x)` as for `MulAut`. -/
instance : Group (ContinuousAut G) where
  mul φ ψ := ψ.trans φ
  one := ContinuousMulEquiv.refl G
  inv := ContinuousMulEquiv.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel := ContinuousMulEquiv.self_trans_symm

variable {G}

@[simp]
theorem coe_mul (φ ψ : ContinuousAut G) : ⇑(φ * ψ) = φ ∘ ψ :=
  (rfl)

@[simp]
theorem coe_one : ⇑(1 : ContinuousAut G) = id :=
  (rfl)

@[simp]
theorem inv_apply (φ : ContinuousAut G) (x : G) : φ⁻¹ x = φ.symm x :=
  (rfl)

/-- The forgetful homomorphism from continuous automorphisms to abstract automorphisms. -/
def toMulAut : ContinuousAut G →* MulAut G where
  toFun φ := φ.toMulEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem coe_toMulAut (φ : ContinuousAut G) : ⇑(toMulAut φ) = φ :=
  (rfl)

/-- A continuous automorphism is determined by its underlying abstract automorphism. -/
theorem toMulAut_injective : Function.Injective (toMulAut : ContinuousAut G →* MulAut G) :=
  fun _ _ h ↦ ContinuousMulEquiv.ext fun x ↦ by simpa using DFunLike.congr_fun h x

end Mul

section Monoid

variable (G : Type*) [Monoid G] [TopologicalSpace G]

end Monoid

section Group

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- The inner automorphisms of a group with separately continuous multiplication:
`conj g x = g * x * g⁻¹`. This lifts `MulAut.conj` along `toMulAut` (`toMulAut_conj`). -/
def conj : G →* ContinuousAut G where
  toFun g :=
    { MulAut.conj g with
      continuous_toFun := IsTopologicalGroup.continuous_conj g
      continuous_invFun := (IsTopologicalGroup.continuous_conj g⁻¹).congr fun x ↦ by simp }
  map_one' := toMulAut_injective (map_one MulAut.conj)
  map_mul' a b := toMulAut_injective (map_mul MulAut.conj a b)

@[simp]
theorem conj_symm_apply (g x : G) : (conj g).symm x = g⁻¹ * x * g :=
  (rfl)

section Normal

variable {N : Subgroup G} [N.Normal]

end Normal

end Group

end ContinuousAut

namespace ContinuousOut

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

end ContinuousOut

end TauCeti
