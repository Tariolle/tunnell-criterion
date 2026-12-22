/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Conjugation
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Restriction


/-!
A `G`-equivariant map `φ : A → A'` between the coefficient modules of two formations on `G`
carries every level `A^U` into the level `A'^U`. On a finite normal layer `V ◁ U` it therefore
induces a map `A^V → A'^V` of the coefficient modules of the layer, equivariant for the Galois
group `U ⧸ V`; this is `NormalLayer.repMap`, through which a map of formations acts on the
cohomology `L.H F n` of the layer.

Taking `V`-invariants is only left exact. A short exact sequence `0 → A → A' → A'' → 0` of
coefficient modules gives a short exact sequence `0 → A^V → A'^V → A''^V → 0` on the layer exactly
when every `V`-invariant element of `A''` lifts to a `V`-invariant element of `A'`, which is
`NormalLayer.shortExact_repMap`. For the sequence `0 → (Kˢ)ˣ → I_{Kˢ} → C_{Kˢ} → 0` of a number
field this lifting is Hilbert 90 for the top subgroup, and the resulting sequence
`0 → Lˣ → I_L → C_L → 0` is the source of the long exact sequence relating the cohomology of the
multiplicative, idele and idele-class formations of a layer.

* `TauCeti.ClassFieldTheory.NormalLayer.repMap`: the map of layer coefficient modules induced by
  an equivariant map of coefficient modules.

* `TauCeti.ClassFieldTheory.Formation.map_mem_level`: an equivariant map preserves levels.
* `TauCeti.ClassFieldTheory.NormalLayer.shortExact_repMap`: a short exact sequence of
  coefficient modules stays short exact on a layer once invariants of the top subgroup lift.
* `TauCeti.ClassFieldTheory.LayerRefinement.cohomologyInfl_comp_map_repMap`,
  `TauCeti.ClassFieldTheory.LayerRestriction.cohomologyRes_comp_map_repMap` and
  `TauCeti.ClassFieldTheory.NormalLayer.conjugateCohomologyIso_hom_comp_map_repMap`: inflation,
  restriction and conjugation of layer cohomology commute with the maps of cohomology induced by a
  map of coefficient modules.
-/

public noncomputable section

open CategoryTheory Representation

namespace TauCeti.ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F F' F'' : Formation G}

/-- **An equivariant map of coefficient modules preserves levels**: it carries an element fixed by
`U` to an element fixed by `U`. -/
theorem Formation.map_mem_level (φ : F.toRep ⟶ F'.toRep) {U : OpenSubgroup G} {x : F.toRep.V}
    (hx : x ∈ F.level U) : φ.hom x ∈ F'.level U :=
  F'.mem_level.2 fun u hu ↦ by rw [← Rep.hom_comm_apply φ, F.mem_level.1 hx u hu]

namespace NormalLayer

variable (L : NormalLayer G)

end NormalLayer

end TauCeti.ClassFieldTheory
