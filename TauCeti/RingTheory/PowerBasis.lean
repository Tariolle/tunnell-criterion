/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.PowerBasis
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
An `R`-algebra `S` with a power basis `1, x, …, x ^ (d - 1)` retracts onto `R`: the coordinate
along `x ^ 0 = 1` is an `R`-linear map `S → R` sending `1` to `1`. So `R · 1` is a direct summand of
`S`, which is what it takes to descend a span over `S` back to a span over `R`
(`TauCeti.mem_of_mem_span_of_mem_span_range`).

* `PowerBasis.exists_linearMap_apply_one`: an algebra with a power basis retracts onto its scalars.
* `PowerBasis.exists_algebraMap_eq_of_algebraMap_eq_smul`: the scalars are saturated with respect
  to nonzerodivisors: if `n • x` is a scalar for a nonzerodivisor `n`, then so is `x`.
* `PowerBasis.charpoly_lmul_gen`: multiplication by the generator of a power basis has
  characteristic polynomial the minimal polynomial of the generator. This is the endomorphism form
  of Mathlib's `charpoly_leftMulMatrix`.
* `PowerBasis.norm_gen_sub_algebraMap`: the norm of `pb.gen - a` for a scalar `a` is
  `(-1) ^ pb.dim` times the minimal polynomial of the generator evaluated at `a`.
* `PowerBasis.roots_map_minpoly_eq_map_algHom`: in a domain `E`, the roots of the minimal
  polynomial of the generator are the images of the generator under the `R`-algebra embeddings
  `S →ₐ[R] E`, each counted once.
-/

public section

open Polynomial in
/-- The roots in a domain `E` of the minimal polynomial of the generator of a power basis are the
images of the generator under the `R`-algebra embeddings `S →ₐ[R] E`, each counted once, for any
numbering `e` of the embeddings by `Fin pb.dim`. -/
theorem PowerBasis.roots_map_minpoly_eq_map_algHom {R S E : Type*} [CommRing R] [Ring S]
    [CommRing E] [IsDomain E] [Algebra R S] [Algebra R E] (pb : PowerBasis R S)
    (e : Fin pb.dim ≃ (S →ₐ[R] E)) :
    ((minpoly R pb.gen).map (algebraMap R E)).roots =
      Finset.univ.val.map fun i ↦ e i pb.gen := by
  have := (algebraMap R E).domain_nontrivial
  have hrnodup : (Finset.univ.val.map fun i ↦ e i pb.gen).Nodup := by
    rw [Multiset.nodup_map_iff_of_injective]
    · exact Finset.univ.nodup
    · intro i j hij
      exact e.injective (pb.algHom_ext hij)
  have hle : Finset.univ.val.map (fun i ↦ e i pb.gen) ≤
      ((minpoly R pb.gen).map (algebraMap R E)).roots :=
    (Multiset.le_iff_subset hrnodup).2 (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
      exact (pb.liftEquiv' (e i)).property)
  refine (Multiset.eq_of_le_of_card_le hle ?_).symm
  rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  exact (card_roots' _).trans (by
    rw [(minpoly.monic pb.isIntegral_gen).natDegree_map (algebraMap R E), pb.natDegree_minpoly])
