/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.Algebra.Module.SpanRank
public import TauCeti.GroupTheory.Finiteness
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Algebra.Group.Finsupp
public import TauCeti.LinearAlgebra.FreeModule.ModN
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Dimension.Constructions
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.Constructions


/-!
This file develops basic properties of `Group.rank` and `AddGroup.rank`, the minimal number of
generators of a finitely generated group (Nikulin's length `l(M)` when `M` is finite):

* Cyclic groups have generator rank at most `1` (`1` when nontrivial).
* On a finitely generated abelian group `M`, `AddGroup.rank M` agrees with the `ℤ`-submodule
  generator number `(⊤ : Submodule ℤ M).spanFinrank` (`AddGroup.rank_eq_spanFinrank`), and over
  a quotient ring `R` of `ℤ` with `(⊤ : Submodule R M).spanFinrank`
  (`AddGroup.rank_eq_spanFinrank_of_intCast_surjective`).
* On a finitely generated free module over a ring `R` with the strong rank condition and
  surjective `Int.cast : ℤ → R`, `AddGroup.rank M = finrank R M`
  (`AddGroup.rank_eq_finrank_of_intCast_surjective`), in particular for `R = ℤ`
  (`AddGroup.rank_eq_finrank`) and nontrivial `R = ZMod n` (`AddGroup.rank_eq_finrank_zmod`).
* For a finite abelian `p`-group `G` (`IsAddPGroup p G` with `p` prime), the Frattini / Burnside
  reduction identifies `AddGroup.rank G` with `finrank (ZMod p) (ModN G p)`
  (`IsAddPGroup.rank_eq_finrank_modN`), so generator rank is additive on binary and finite indexed
  products of finite abelian `p`-groups (`IsAddPGroup.rank_prod`, `IsAddPGroup.rank_pi`).
* Generator ranks of cyclic groups `ZMod n` (`AddGroup.rank_zmod`, `AddGroup.rank_zmod_prime_pow`)
  and finite products `∀ i, ZMod (n i)` with a common prime divisor (`AddGroup.rank_pi_zmod`).
* Generator rank of a join of two finitely generated subgroups (`Subgroup.rank_sup_le`).

* `Group.rank_le_one_of_isCyclic`, `Group.rank_eq_one_of_isCyclic` (and additive counterparts)
* `AddGroup.rank_eq_spanFinrank`, `AddGroup.rank_eq_spanFinrank_of_intCast_surjective`
* `AddGroup.rank_eq_finrank_of_intCast_surjective`, `AddGroup.rank_eq_finrank`,
  `AddGroup.rank_eq_finrank_zmod`
* `IsAddPGroup.eq_top_of_map_mkQ_eq_top`, `IsAddPGroup.rank_eq_finrank_modN`,
  `IsAddPGroup.rank_prod`, `IsAddPGroup.rank_pi`
* `AddGroup.rank_zmod`, `AddGroup.rank_zmod_prime_pow`, `AddGroup.rank_pi_zmod`
* `Subgroup.rank_sup_le`, `AddSubgroup.rank_sup_le`

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.1.
-/

public section

namespace Group

end Group

variable {M : Type*} [AddCommGroup M]

namespace AddGroup

open Module

variable (M) in
/-- The least number of generators of a finitely generated abelian group, Mathlib's
`AddGroup.rank`, is its least number of generators as a `ℤ`-module, Mathlib's
`Submodule.spanFinrank`. -/
theorem rank_eq_spanFinrank [AddGroup.FG M] :
    AddGroup.rank M = (⊤ : Submodule ℤ M).spanFinrank := by
  classical
  have h (s : Set M) : AddSubgroup.closure s = ⊤ ↔ Submodule.span ℤ s = ⊤ := by
    rw [← Submodule.span_int_eq_addSubgroupClosure, ← Submodule.toAddSubgroup_inj,
      Submodule.top_toAddSubgroup]
  apply le_antisymm
  · obtain ⟨S, -, hS⟩ := AddGroup.rank_spec M
    have hfg : (⊤ : Submodule ℤ M).FG := ⟨S, (h _).mp hS⟩
    obtain ⟨S, hcard, hS⟩ := hfg.exists_span_finset_card_eq_spanFinrank
    exact hcard ▸ AddGroup.rank_le ((h _).mpr hS)
  · obtain ⟨S, hcard, hS⟩ := AddGroup.rank_spec M
    rw [← (h _).mp hS, ← hcard, ← Set.ncard_coe_finset]
    exact Submodule.spanFinrank_span_le_ncard_of_finite S.finite_toSet

/-- Over a ring `R` that is a quotient of `ℤ`, such as `ZMod n`, the least number of generators
of a finitely generated `R`-module as an abelian group is its least number of generators as an
`R`-module. -/
theorem rank_eq_spanFinrank_of_intCast_surjective (R : Type*) [Ring R] [Module R M]
    (hR : Function.Surjective (Int.cast : ℤ → R)) [AddGroup.FG M] :
    AddGroup.rank M = (⊤ : Submodule R M).spanFinrank := by
  rw [rank_eq_spanFinrank, ← Submodule.spanFinrank_restrictScalars_eq (R := ℤ) (S := R)
    (by simpa using hR), Submodule.restrictScalars_top]

/-- Over a ring `R` with the strong rank condition that is a quotient of `ℤ`, such as `ℤ` or a
prime field `ZMod p`, a free `R`-module that is finitely generated as an abelian group needs
exactly `finrank R M` generators. -/
theorem rank_eq_finrank_of_intCast_surjective (R : Type*) [Ring R] [StrongRankCondition R]
    [Module R M] [Module.Free R M] (hR : Function.Surjective (Int.cast : ℤ → R)) [AddGroup.FG M] :
    AddGroup.rank M = finrank R M := by
  rw [rank_eq_spanFinrank_of_intCast_surjective R hR, Module.finrank_eq_spanFinrank_of_free]

variable (M) in
/-- A finitely generated free abelian group needs exactly `finrank ℤ M` generators. -/
theorem rank_eq_finrank [AddGroup.FG M] [Module.Free ℤ M] :
    AddGroup.rank M = finrank ℤ M :=
  rank_eq_finrank_of_intCast_surjective ℤ (fun n ↦ ⟨n, Int.cast_id⟩)

end AddGroup

namespace IsAddPGroup

end IsAddPGroup

namespace Subgroup

end Subgroup
