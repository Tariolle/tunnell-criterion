/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Units
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.LayerInvariant
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.ClassFormation


/-!
Let `K` be a nonarchimedean local field with separable closure `Kˢ` and absolute Galois group
`G_K`. The formation `TauCeti.ClassFieldTheory.unitsFormation K` of the multiplicative group
`(Kˢ)ˣ`, written additively, is a **class formation** (`localClassFormation`): its finite normal
layers `V ◁ U`, the finite Galois extensions `E'/E` inside `Kˢ`, satisfy the axioms of
`TauCeti.ClassFieldTheory.ClassFormation` with invariant map the invariant
`TauCeti.ClassFieldTheory.layerInv` of the layer, that is, inflation into `Br E = H²(U, (Kˢ)ˣ)`
followed by the local invariant of `E`. The axioms come from:

* Hilbert 90, for the vanishing of `H¹` and the injectivity of inflation;
* the local invariant `TauCeti.ClassFieldTheory.invMap` and its restriction and corestriction
  squares, for the compatibility with restriction, inflation and conjugation;
* the local `H²` bound, through `invMap` being an isomorphism, for the range of the invariant.

On a layer `V ◁ G_K` over `K` itself, the invariant of the class formation is the local invariant
of `K` on the Brauer class inflated by `TauCeti.ClassFieldTheory.brInfl`
(`localClassFormation_inv`), so the invariant of the class formation and the invariant of the
local Brauer group carry one normalization.

* `TauCeti.ClassFieldTheory.localClassFormation K`: the class formation of the units of a
  separable closure of a nonarchimedean local field.

* `TauCeti.ClassFieldTheory.localClassFormation_inv`: on a layer over `K`, the invariant of the
  class formation is `invMap K ∘ brInfl`.

* E. Artin and J. Tate, *Class Field Theory*, Chapter XIV, §1.
* J.-P. Serre, *Local Fields*, Chapter XI, §§1–3.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open _root_.groupCohomology ContCohomology

/-! ### Layers over `K` and the Brauer group -/

section OfOpenNormal

variable {K : Type} [Field K]

/-- The identification `g ↦ g` of `G_K` with the ground subgroup `⊤` of the layer `V ◁ G_K`. -/
private def groundOfOpenNormalHom (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) :
    AbsoluteGaloisGroup K →ₜ* (NormalLayer.ofOpenNormal V).ground.toSubgroup where
  toFun g := ⟨g, (NormalLayer.ground_ofOpenNormal V).symm ▸ OpenSubgroup.mem_top g⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_id.subtype_mk _

end OfOpenNormal

/-! ### The local class formation -/

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **The local class formation**: the formation of the units of a separable closure of a
nonarchimedean local field `K` is a class formation, with the invariant `layerInv` of a layer as
invariant map. -/
def localClassFormation : ClassFormation (unitsFormation K) where
  subsingleton_h1 := subsingleton_h1_unitsFormation
  inv := layerInv K
  inv_injective := layerInv_injective K
  range_inv := range_layerInv K
  inv_restrict := layerInv_cohomologyRes K
  inv_infl := layerInv_cohomologyInfl K
  inv_conj L g x := layerInv_conjugateCohomologyIso K L g x

end TauCeti.ClassFieldTheory
