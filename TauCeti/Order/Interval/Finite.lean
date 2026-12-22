/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Lemmas
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic


/-!
A finite family of points of a nonempty preorder without a maximal element misses a nonempty open
interval. In a linear order, a set meeting an open interval `(a, b)` in a finite set has no points
accumulating at `a` from the right: its points above `a` are bounded below by some `c > a`
(`TauCeti.exists_lt_forall_le_of_finite_inter_Ioo`).

A finite set of points cuts every closed interval of a linear order into finitely many closed
pieces whose interiors avoid it. `TauCeti.Icc_induction_of_disjoint_Ioo` proves a two-endpoint
property of closed intervals by checking it on such pieces and gluing at shared endpoints.

Between two points `a₀ < a₁` of a finite set `C` in a linear order, the points of `C ∩ [a₀, a₁]`
can be listed in increasing order `a₀ = d 0 < ⋯ < d (m + 1) = a₁`, with no point of `C` between
two consecutive ones (`Set.Finite.exists_strictMono_fin_consecutive`). In a densely ordered linear
order there is also a finite version with exactly one point of `C` in each band: points
`b 0 < ⋯ < b m` chosen strictly between consecutive points of `C ∩ [a₀, a₁]` avoid `C`, and
`[a₀, b 0]`, each `[b i, b (i + 1)]` and `[b m, a₁]` contain exactly one point of `C`
(`Set.Finite.exists_strictMono_notMem_inter_Icc_eq_singleton`).
-/

public section

open Set

namespace TauCeti

/-- **Induction over closed intervals cut by a finite set.** Let `Q c d` be a property of the
endpoints of closed intervals `[c, d]` contained in `s`. If `Q` holds on every such interval
whose interior avoids the finite set `p`, and `Q` is preserved by concatenation at a shared
endpoint inside `s`, then `Q` holds on every closed interval contained in `s`. -/
theorem Icc_induction_of_disjoint_Ioo {α : Type*} [LinearOrder α] {p : Finset α} {s : Set α}
    {Q : α → α → Prop}
    (hbase : ∀ c d : α, c ≤ d → Icc c d ⊆ s → Disjoint (↑p : Set α) (Ioo c d) → Q c d)
    (hglue : ∀ c m d : α, c ≤ m → m ≤ d → Icc c d ⊆ s → Q c m → Q m d → Q c d) {c d : α}
    (hcd : c ≤ d) (hs : Icc c d ⊆ s) : Q c d := by
  -- Induct on `p`: a new point `m` inside `(c, d)` splits `[c, d]` into `[c, m]` and `[m, d]`.
  induction p using Finset.induction_on generalizing c d with
  | empty => exact hbase c d hcd hs (by simp)
  | insert m p _ ih =>
    refine ih (fun c d hcd hs hdisj => ?_) hcd hs
    simp only [Finset.coe_insert, disjoint_insert_left] at hbase
    by_cases hm : m ∈ Ioo c d
    · exact hglue c m d hm.1.le hm.2.le hs
        (hbase c m hm.1.le ((Icc_subset_Icc_right hm.2.le).trans hs)
          ⟨by simp, hdisj.mono_right (Ioo_subset_Ioo_right hm.2.le)⟩)
        (hbase m d hm.2.le ((Icc_subset_Icc_left hm.1.le).trans hs)
          ⟨by simp, hdisj.mono_right (Ioo_subset_Ioo_left hm.1.le)⟩)
    · exact hbase c d hcd hs ⟨hm, hdisj⟩

end TauCeti
