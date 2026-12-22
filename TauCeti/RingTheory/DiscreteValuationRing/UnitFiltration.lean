/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DiscreteValuationRing.Uniformizer
public import TauCeti.RingTheory.LocalRing.UnitFiltration


/-!
Let `S` be a discrete valuation ring with maximal ideal `𝔪` and residue field `k`. Fixing a
uniformizer `π` identifies each positive graded piece `U_{n+1} / U_{n+2}` of
`TauCeti.IsLocalRing.unitFiltration` with the additive group of `k`: the class of a principal unit
`u` with `(u : S) - 1 = y * π ^ (n + 1)` is sent to `residue S y`. If `π' = π * a` for a unit `a`,
the coordinate relative to `π` equals `(residue S a) ^ (n + 1)` times the coordinate relative to
`π'` (equivalently, replacing `π` by `π'` divides the coordinate by `(residue S a) ^ (n + 1)`).

* `TauCeti.IsDiscreteValuationRing.unitFiltrationGradedSuccEquivResidueFieldOfUniformizer`:
  the additive isomorphism `Additive (UnitFiltrationGraded S (n + 1)) ≃+ ResidueField S`
  determined by a uniformizer `π`.

* `TauCeti.IsDiscreteValuationRing.mem_unitFiltration_iff_mul_irreducible_mem`: membership in
  `U_i` read after multiplying `(u : S) - 1` by a uniformizer.
* `unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_eq_residue` and
  `unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_change` (in
  `TauCeti.IsDiscreteValuationRing`): explicit representative evaluation and
  change-of-uniformizer scaling.

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §2.
-/

public section

open IsLocalRing TauCeti.IsLocalRing

namespace TauCeti.IsDiscreteValuationRing

variable {S : Type*} [CommRing S] [IsDomain S] [_root_.IsDiscreteValuationRing S]

/-- Fixing a uniformizer `π` identifies the `n`-th positive graded piece `U_{n+1} / U_{n+2}` of
the unit filtration with the additive residue field, sending the class of `u` with
`(u : S) - 1 = y * π ^ (n + 1)` to `residue S y`. -/
noncomputable def unitFiltrationGradedSuccEquivResidueFieldOfUniformizer (n : ℕ) (π : S)
    (hπ : Irreducible π) :
    Additive (UnitFiltrationGraded S (n + 1)) ≃+ ResidueField S :=
  (unitFiltrationGradedSuccEquivMaximalIdealGraded S n).toAdditive.trans <|
    (AddEquiv.additiveMultiplicative _).trans <|
      (residueFieldEquivMaximalIdealGradedOfUniformizer π hπ (n + 1)).symm.toAddEquiv

end TauCeti.IsDiscreteValuationRing
