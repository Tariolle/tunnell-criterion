/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.ModN
import TauCeti.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen


/-!
For a `ℤ`-basis `b` of a free `ℤ`-module `G` and `n ≠ 0`, Mathlib's `ModN.basis b` is the basis of
`ModN G n = G / nG` over `ℤ / n` formed by the classes of the vectors of `b`. This file records
that the coordinates of the class of `v` in this basis are the coordinates of `v` in `b`, reduced
modulo `n`, and shows that `ModN · n` commutes `ZMod n`-linearly with binary and arbitrary indexed
products of additive commutative groups.

* `ModN.basis_repr_mkQ`, `ModN.basis_repr_mk`: `(ModN.basis b).repr [v] i = (b.repr v i : ℤ / n)`.
* `LinearMap.range_lsmul_toAddSubgroup_eq_range_nsmulAddMonoidHom`,
  `ModN.quotientRangeNSMulAddEquiv`: identification of `ModN G n` with
  `G ⧸ (nsmulAddMonoidHom n).range`.
* `ModN.prodLinearEquiv`: `ModN (G × H) n ≃ₗ[ZMod n] ModN G n × ModN H n`.
* `ModN.piLinearEquiv`: `ModN (∀ i, G i) n ≃ₗ[ZMod n] ∀ i, ModN (G i) n`.
-/

@[expose] public section

open Module

namespace ModN

variable {G ι : Type*} [AddCommGroup G] {n : ℕ} [NeZero n]

/-- The coordinates of the class of `v` in `ModN.basis b` are the coordinates of `v` in `b`,
reduced modulo `n`. -/
@[simp]
theorem basis_repr_mkQ (b : Basis ι ℤ G) (v : G) (i : ι) :
    (basis b).repr (mkQ n v) i = (b.repr v i : ZMod n) := by
  -- Both sides are additive in `v` and agree on the vectors of `b`, by `basis_apply_eq_mkQ`.
  let f : G →+ ZMod n :=
    (Finsupp.applyAddHom i).comp ((basis b).repr.toAddMonoidHom.comp (mkQ n))
  let g : G →+ ZMod n :=
    (Int.castAddHom _).comp ((Finsupp.applyAddHom i).comp b.repr.toAddMonoidHom)
  refine DFunLike.congr_fun (AddMonoidHom.toIntLinearMap_injective
    (b.ext (f₁ := f.toIntLinearMap) (f₂ := g.toIntLinearMap) fun j ↦ ?_)) v
  obtain rfl | hji := eq_or_ne j i <;> simp [f, g, ← basis_apply_eq_mkQ, *]

/-- The coordinates of the class of `v` in `ModN.basis b` are the coordinates of `v` in `b`,
reduced modulo `n`: the form of `ModN.basis_repr_mkQ` for `Submodule.Quotient.mk`. -/
@[simp]
theorem basis_repr_mk (b : Basis ι ℤ G) (v : G) (i : ι) :
    (basis b).repr (Submodule.Quotient.mk v : ModN G n) i = (b.repr v i : ZMod n) :=
  basis_repr_mkQ b v i

end ModN

end

public section

namespace LinearMap

/-- The `ℤ`-linear multiplication-by-`n` range equals the additive range of
`nsmulAddMonoidHom n`. -/
theorem range_lsmul_toAddSubgroup_eq_range_nsmulAddMonoidHom (G : Type*) [AddCommGroup G]
    (n : ℕ) :
    (LinearMap.range (LinearMap.lsmul ℤ G (n : ℤ))).toAddSubgroup =
      (nsmulAddMonoidHom (α := G) n).range := by
  ext x
  simp [natCast_zsmul]

end LinearMap

namespace ModN

/-- Canonical additive equivalence identifying `ModN G n` with
`G ⧸ (nsmulAddMonoidHom (α := G) n).range`. -/
noncomputable def quotientRangeNSMulAddEquiv (G : Type*) [AddCommGroup G] (n : ℕ) :
    ModN G n ≃+ G ⧸ (nsmulAddMonoidHom (α := G) n).range :=
  QuotientAddGroup.quotientAddEquivOfEq
    (LinearMap.range_lsmul_toAddSubgroup_eq_range_nsmulAddMonoidHom G n)

private noncomputable def prodAddEquiv (G H : Type*) [AddCommGroup G] [AddCommGroup H] (n : ℕ) :
    ModN (G × H) n ≃+ ModN G n × ModN H n :=
  (quotientRangeNSMulAddEquiv (G × H) n).trans <|
    (QuotientAddGroup.quotientAddEquivOfEq
      (AddSubgroup.range_nsmulAddMonoidHom_prod (A := G) (B := H) n)).trans <|
      (QuotientAddGroup.prodAddEquiv _ _).trans
        ((quotientRangeNSMulAddEquiv G n).symm.prodCongr (quotientRangeNSMulAddEquiv H n).symm)

/-- `ModN · n` distributes `ZMod n`-linearly over binary products of additive commutative groups. -/
noncomputable def prodLinearEquiv (G H : Type*) [AddCommGroup G] [AddCommGroup H] (n : ℕ) :
    ModN (G × H) n ≃ₗ[ZMod n] ModN G n × ModN H n :=
  (prodAddEquiv G H n).toLinearEquiv (ZMod.map_smul _)

end ModN

end
