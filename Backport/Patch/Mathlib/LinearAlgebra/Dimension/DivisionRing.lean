/-
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Johannes Hölzl, Sander Dahmen,
Kim Morrison, Chris Hughes, Anne Baanen, Junyan Xu

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Backport.Patch.Mathlib.Algebra.Algebra.Hom
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.Algebra.Order.Hom.MonoidWithZero
public import Backport.Patch.Mathlib.Algebra.Polynomial.Basic
public import Backport.Patch.Mathlib.Algebra.Polynomial.Coeff
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.Operations
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Algebra.Ring.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Defs
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.Constructions
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.LinearAlgebra.Prod
public import Backport.Patch.Mathlib.LinearAlgebra.TensorProduct.Tower
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic

/- Declarations of `Mathlib.LinearAlgebra.Dimension.DivisionRing` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Dimension of vector spaces

In this file we provide results about `Module.rank` and `Module.finrank` of vector spaces
over division rings.

## Main statements

For vector spaces (i.e. modules over a division ring), we have

* `rank_quotient_add_rank_of_divisionRing`: if `V₁` is a submodule of `V`, then
  `Module.rank (V/V₁) + Module.rank V₁ = Module.rank V`.
* `DivisionRing.hasRankNullity`: The rank-nullity theorem for division rings.
* `Submodule.rank_span_le_rank`: The `K`-rank of the `K`-span of an `R`-submodule `M` of `V`
  is at most the `R`-rank of `M`.

See also `Mathlib/LinearAlgebra/Dimension/ErdosKaplansky.lean` for the Erdős-Kaplansky theorem.
-/

public section

noncomputable section

universe u₀ u v

variable {K : Type u} {V V₁ V₂ V₃ : Type v}

open Cardinal Submodule Function Set Module

section Module

section DivisionRing

variable [DivisionRing K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup V₁] [Module K V₁]

section

variable [AddCommGroup V₂] [Module K V₂]
variable [AddCommGroup V₃] [Module K V₃]

open LinearMap

end

namespace Submodule

variable {R : Type*} [CommRing R] [Nontrivial R]
variable [SMulWithZero R K] [FaithfulSMul R K] [IsScalarTower R K K]
variable [Module R V] [IsScalarTower R K V]
variable (M : Submodule R V)

/-- If every `R`-linearly independent subset of `M` is `K`-linearly independent, then the
`K`-rank of the `K`-span of `M` equals the `R`-rank of `M`. -/
theorem rank_span_eq_rank_of_linearIndepOn
    (H : ∀ s ⊆ (M : Set V), LinearIndepOn R id s → LinearIndepOn K id s) :
    Module.rank K (span K (M : Set V)) = Module.rank R M := by
  apply le_antisymm (rank_span_le_rank M)
  rw [Module.rank_def]
  refine ciSup_le' fun s ↦ ?_
  apply LinearIndependent.cardinal_le_rank (v := fun x ↦ ⟨(x.val : V), subset_span x.val.property⟩)
  apply LinearIndependent.of_comp (span K (M : Set V)).subtype
  have hli := s.property.map' M.subtype (ker_subtype _)
  exact (linearIndepOn_id_range_iff hli.injective).mp
    (H _ (Set.range_subset_iff.mpr fun x ↦ (x : M).property) hli.linearIndepOn_id)

/-- If every `R`-linearly independent subset of `M` is `K`-linearly independent, then the
`K`-rank of the `K`-span of `M` equals the `R`-rank of `M`.

This is the `Module.finrank` version of `Submodule.rank_span_eq_rank_of_linearIndepOn`; see also
`Submodule.finrank_span_eq_finrank` for an equality in a different setting. -/
theorem finrank_span_eq_finrank_of_linearIndepOn
    (H : ∀ s ⊆ (M : Set V), LinearIndepOn R id s → LinearIndepOn K id s) :
    finrank K (span K (M : Set V)) = finrank R M :=
  congrArg Cardinal.toNat (rank_span_eq_rank_of_linearIndepOn M H)

/-- If the `R`-rank of a finitely generated `R`-module `M` is at most the `K`-rank of the `K`-span
of `M`, then every `R`-linearly independent subset of `M` is `K`-linearly independent. -/
theorem linearIndepOn_of_finrank_le_finrank_span (hfg : M.FG)
    (h : finrank R M ≤ finrank K (span K (M : Set V)))
    {s : Set V} (hsM : s ⊆ M) (hs : LinearIndepOn R id s) :
    LinearIndepOn K id s := by
  obtain ⟨b, hbs, hb, hbK⟩ := exists_linearIndependent K s
  obtain ⟨c, hcM, hbc, hMc, hcK⟩ := exists_linearIndepOn_id_extension hbK (hbs.trans hsM)
  suffices c = s ∪ (c \ b) from hcK.mono (by grind)
  have hdisj : Disjoint (span R s) (span R (c \ b)) := by
    apply Disjoint.mono (span_le_restrictScalars R K s) (span_le_restrictScalars R K (c \ b))
    rw [disjoint_restrictScalars_iff, ← hb]
    apply disjoint_span_of_linearIndepOn_id_union disjoint_sdiff_right
    simpa [union_eq_self_of_subset_left hbc]
  have : Module.Finite R M := .of_fg hfg
  have hcR : LinearIndepOn R id c := hcK.linearIndependent.restrict_scalars' R
  have hu : LinearIndepOn R id (s ∪ (c \ b)) := hs.id_union (hcR.mono sdiff_subset) hdisj
  have huM : s ∪ (c \ b) ⊆ M := union_subset hsM (by grind)
  refine eq_of_subset_of_ncard_le (by grind) ?_ ?_
  · grw [← finrank_span_set_eq_ncard hu, finrank_mono (span_le.mpr huM), h,
      le_antisymm (span_le.mpr hMc) (span_mono hcM), finrank_span_set_eq_ncard hcK]
  · exact (hu.linearIndependent.codRestrict M (fun x ↦ huM x.property)).finite

/-- The `K`-rank of the `K`-span of a finitely generated `M` is equal to the `R`-rank of `M` if
and only if every `R`-linearly independent subset of `M` is `K`-linearly independent. See also
`Submodule.finrank_span_eq_finrank` for an equality in a different setting. -/
theorem finrank_span_eq_finrank_iff (hfg : M.FG) :
    finrank K (span K (M : Set V)) = finrank R M ↔
      ∀ s ⊆ (M : Set V), LinearIndepOn R id s → LinearIndepOn K id s :=
  ⟨fun h _ ↦ linearIndepOn_of_finrank_le_finrank_span M hfg h.ge,
    finrank_span_eq_finrank_of_linearIndepOn M⟩

end Submodule

end DivisionRing

end Module
