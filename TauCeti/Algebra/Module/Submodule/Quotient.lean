/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Data.Set.Countable
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Ideal.Defs
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.Constructions
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.RingTheory.Int.Basic


/-!
This file records the generic order correspondence between a submodule interval and submodules of
the associated quotient, and the identifications of *subquotients* `↥B ⧸ A` that a linear map
induces when it is injective or surjective.  The submodule-map facts behind these,
`Submodule.mapIic_symm_apply` and `LinearMap.map_equivMapOfInjective_comap_subtype`, live in
`TauCeti.Algebra.Module.Submodule.Map`.

* `Submodule.iccOrderIsoQuotientOfMapEq`: the interval/quotient correspondence for a
  specified copy of the lower endpoint inside the upper endpoint.
* `LinearMap.mapSubquotientEquivOfInjective`: an injective linear map identifies the subquotient of
  the images of two submodules with the subquotient of the two submodules themselves.
* `LinearMap.comapSubquotientEquivOfSurjective`: a surjective linear map identifies the subquotient
  of the preimages of two submodules with the subquotient of the two submodules themselves.
* `LinearMap.quotientEquivRangeQuotientMap`: a linear map whose kernel lies below a submodule
  identifies the quotient by that submodule with the corresponding quotient of its range, and
  `LinearMap.ker_mkQ_comp_rangeRestrict` is the kernel computation behind it.
* `Module.Basis.mem_span_range_smul_iff`: rescaling the vectors of a basis `b` by scalars `a i`,
  a vector lies in the span of the `a i • b i` exactly when its `i`-th coordinate is divisible by
  `a i`; `Module.Basis.mem_span_range_smul_comp_iff` is the same criterion for rescaled vectors
  selected by an embedding `e`.
* `Module.Basis.quotientSpanSMulEquiv`: the quotient by the span of the rescaled basis vectors
  `a i • b i` is the product of the quotients of the ring by the principal ideals of the `a i`.
  Unlike the diagonal-basis results below, the scalars may be zero divisors or zero.
* `Submodule.eq_span_of_diagonal_basis`: a submodule with a basis diagonal relative to a family
  of ambient vectors is the span of the rescaled vectors, so the results below are derived from
  the rescaled-basis ones.
* `Submodule.mem_iff_dvd_repr_of_diagonal_basis` and `Submodule.map_equivFun_eq_pi_span`:
  a submodule with a specified diagonal basis consists of the vectors whose ambient coordinates
  are divisible by the diagonal coefficients, so the ambient coordinate isomorphism carries it
  onto the product of the principal ideals of those coefficients.
* `Submodule.quotientEquivPiSpanOfBasis`: a quotient by a submodule with a specified diagonal
  basis is a product of quotients of the ring by the principal ideals of the diagonal
  coefficients.
* `Submodule.quotientEquivPiZModOfBasis`: over `ℤ`, such a quotient is a product of cyclic groups
  with the specified diagonal orders.

The diagonal quotient construction follows Mathlib's
`Submodule.quotientEquivPiSpan` and `Submodule.quotientEquivPiZMod`, with the bases and diagonal
coefficients made explicit so an externally normalized Smith form can be retained.
-/

public section

namespace Submodule

section QuotientInterval

section Order

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Submodules of `q` containing a submodule whose ambient image is `p` are the same as ambient
submodules in the interval from `p` to `q`. -/
private def iciSubmoduleOrderIsoIcc {p q : Submodule R M} (r : Submodule R q)
    (hr : r.map q.subtype = p) : Set.Ici r ≃o Set.Icc p q where
  toFun N := ⟨(q.mapIic N.val : Submodule R M), by
    refine ⟨?_, (q.mapIic N.val).property⟩
    rw [coe_mapIic_apply, ← hr]
    exact map_mono N.property⟩
  invFun N := ⟨q.mapIic.symm ⟨N.val, N.property.2⟩, by
    rw [mapIic_symm_apply]
    exact (le_comap_map q.subtype r).trans (comap_mono (hr.le.trans N.property.1))⟩
  left_inv N := Subtype.ext (q.mapIic.symm_apply_apply N.val)
  right_inv N := Subtype.ext <| congrArg (fun P : Set.Iic q ↦ (P : Submodule R M))
    (q.mapIic.apply_symm_apply ⟨N.val, N.property.2⟩)
  map_rel_iff' := Subtype.coe_le_coe.trans q.mapIic.le_iff_le

private theorem coe_iciSubmoduleOrderIsoIcc_symm_apply {p q : Submodule R M}
    (r : Submodule R q) (hr : r.map q.subtype = p) (N : Set.Icc p q) :
    (((iciSubmoduleOrderIsoIcc r hr).symm N).val : Submodule R q) =
      N.val.comap q.subtype :=
  mapIic_symm_apply q ⟨N.val, N.property.2⟩

end Order

section Quotient

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The interval correspondence for a specified copy `r` of the lower endpoint inside `q`. -/
def iccOrderIsoQuotientOfMapEq {p q : Submodule R M} (r : Submodule R q)
    (hr : r.map q.subtype = p) : Set.Icc p q ≃o Submodule R (q ⧸ r) :=
  (iciSubmoduleOrderIsoIcc r hr).symm.trans (comapMkQRelIso r).symm

/-- A representative belongs to the quotient submodule in the interval correspondence exactly
when its underlying ambient element belongs to the corresponding interval submodule. -/
@[simp]
theorem mk_mem_iccOrderIsoQuotientOfMapEq_iff {p q : Submodule R M} (r : Submodule R q)
    (hr : r.map q.subtype = p) (N : Set.Icc p q) (x : q) :
    Submodule.Quotient.mk x ∈ iccOrderIsoQuotientOfMapEq r hr N ↔
      (x : M) ∈ N.val := by
  rw [iccOrderIsoQuotientOfMapEq, OrderIso.trans_apply]
  have hcomap : ((comapMkQRelIso r).symm ((iciSubmoduleOrderIsoIcc r hr).symm N)).comap r.mkQ =
      (((iciSubmoduleOrderIsoIcc r hr).symm N).val : Submodule R q) :=
    congrArg Subtype.val
      ((comapMkQRelIso r).apply_symm_apply ((iciSubmoduleOrderIsoIcc r hr).symm N))
  rw [← r.mkQ_apply, ← mem_comap, hcomap, coe_iciSubmoduleOrderIsoIcc_symm_apply, mem_comap,
    subtype_apply]

end Quotient

end QuotientInterval

end Submodule

namespace LinearMap

section Subquotient

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

end Subquotient

end LinearMap

namespace Module.Basis

section DiagonalQuotient

variable {R M ι : Type*}

section CommSemiring

variable [CommSemiring R] [AddCommMonoid M] [Module R M]

end CommSemiring

variable [CommRing R] [AddCommGroup M] [Module R M] [Finite ι]

end DiagonalQuotient

end Module.Basis

namespace Submodule

section DiagonalQuotient

open Module

variable {R M ι : Type*}

section CommSemiring

variable [CommSemiring R] [AddCommMonoid M] [Module R M]

end CommSemiring

variable [CommRing R] [AddCommGroup M] [Module R M] [Finite ι]

end DiagonalQuotient

end Submodule
