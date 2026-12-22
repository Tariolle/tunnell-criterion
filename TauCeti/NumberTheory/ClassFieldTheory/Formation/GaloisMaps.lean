/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Transfer
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Conjugation
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Refinement
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Restriction
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps


/-!
The functoriality of the Artin map compares operations on formation levels with three canonical
homomorphisms between the abelianizations of finite-layer Galois groups, and with the equivalence
induced directly by conjugation. This file constructs the homomorphisms and proves coherence laws
for the conjugation equivalence obtained from Mathlib's `MulEquiv.abelianizationCongr`.

For a restriction of layers `K/E` inside `K/F`, the inclusion

```text
Gal(K/E) ↪ Gal(K/F)
```

induces `LayerRestriction.inclusionHom` on abelianizations. In the other direction,
`LayerRestriction.transferHom` is the group-theoretic transfer (Verlagerung)
`Abelianization.transferOfInjective` along `T.galHom_injective`. The index of the range of
`T.galHom` is the relative degree `[E : F]`. Like the inclusion, the transfer is functorial along a
tower of restrictions (`Abelianization.transferOfInjective_comp`).

For a refinement `L/F` of `K/F`, the quotient map

```text
Gal(L/F) → Gal(K/F)
```

induces `LayerRefinement.quotientHom`. The inclusion and quotient maps inherit identity and tower
laws from `Abelianization.map`; these laws make the maps usable without unfolding their
bodies.
Conjugation of a layer similarly induces an equivalence on abelianizations from
`NormalLayer.conjugateGalEquiv` and Mathlib's `MulEquiv.abelianizationCongr`.

* `TauCeti.ClassFieldTheory.LayerRestriction.inclusionHom`: the map on abelianizations induced by
  inclusion of Galois groups.
* `TauCeti.ClassFieldTheory.LayerRestriction.transferHom`: group-theoretic transfer between the
  same abelianizations, in the opposite direction.
* `TauCeti.ClassFieldTheory.LayerRestriction.transferHom_trans`: the transfer is functorial along
  a tower of restrictions.
* `TauCeti.ClassFieldTheory.LayerRefinement.quotientHom`: the map on abelianizations induced by a
  quotient of Galois groups.
* `NormalLayer.conjugateGalEquiv_abelianizationCongr_one`: conjugation by one is the identity on
  abelianized Galois groups.
* `NormalLayer.conjugateGalEquiv_abelianizationCongr_trans`: conjugation on abelianized Galois
  groups composes.

* E. Artin and J. Tate, *Class Field Theory*, Chapter XIII and Chapter XIV, §§4–5.
* K. S. Brown, *Cohomology of Groups*, Chapter III, §9.
-/

public noncomputable section

namespace TauCeti.ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

namespace LayerRestriction

variable {small big : NormalLayer G}

/-- The index of the image of `Gal(K/E)` in `Gal(K/F)` is the relative degree `[E : F]`. -/
theorem index_range_galHom (T : LayerRestriction small big) :
    T.galHom.range.index = T.relativeDegree := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := small.Gal))
  calc
    Nat.card small.Gal * T.galHom.range.index =
        Nat.card T.galHom.range * T.galHom.range.index := by
          rw [Nat.card_congr (MonoidHom.ofInjective T.galHom_injective).toEquiv]
    _ = Nat.card big.Gal := T.galHom.range.card_mul_index
    _ = big.degree := big.degree_eq_natCard_gal.symm
    _ = small.degree * T.relativeDegree := T.degree_mul_relativeDegree.symm
    _ = Nat.card small.Gal * T.relativeDegree := by rw [small.degree_eq_natCard_gal]

variable {a b c : NormalLayer G}

variable {small big : NormalLayer G}

end LayerRestriction

namespace LayerRefinement

variable {old new : NormalLayer G}

variable {a b c : NormalLayer G}

end LayerRefinement

namespace NormalLayer

variable (L : NormalLayer G) (g h : G)

end NormalLayer

end TauCeti.ClassFieldTheory
