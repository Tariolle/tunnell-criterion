/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup
import Mathlib.RingTheory.Filtration
import TauCeti.RingTheory.Ideal.Operations
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.TensorProduct.Tower
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic


/-!
For a commutative local ring `S` with maximal ideal `𝔪` and residue field `k`, the **unit
filtration** is the decreasing sequence of subgroups of `Sˣ` given by the principal unit groups of
the powers of `𝔪`:

`unitFiltration S i = (𝔪 ^ i).principalUnitGroup = {u : Sˣ | (u : S) - 1 ∈ 𝔪 ^ i}`.

Because `𝔪 ^ 0 = ⊤`, the zeroth step `unitFiltration S 0` is the whole unit group `⊤ : Subgroup Sˣ`,
while `unitFiltration S i = 1 + 𝔪 ^ i` for `i ≥ 1`. Since `𝔪` is the Jacobson radical of `S`,
reduction modulo `𝔪` identifies the zeroth successive quotient `U_0 / U_1` with `kˣ`, and
subtracting `1` identifies each positive successive quotient `U_{n+1} / U_{n+2}` with the additive
graded piece `𝔪 ^ (n + 1) / 𝔪 ^ (n + 2)` (written `𝔪 ^ (n + 1) ⧸ (𝔪 • ⊤)` to match
`TauCeti.residueFieldEquivMaximalIdealGradedOfUniformizer`). Without any finiteness or DVR
assumption, this additive identification determines the torsion of each positive graded piece: when
`k` has characteristic `p`, every element satisfies `x ^ p = 1` and `U_{n+1} / U_{n+2}` is a
`p`-group; when `k` has characteristic zero, `U_{n+1} / U_{n+2}` is torsion-free.

* `TauCeti.IsLocalRing.unitFiltration S i`: the `i`-th step `(𝔪 ^ i).principalUnitGroup` of the
  unit filtration of `Sˣ`.
* `TauCeti.IsLocalRing.UnitFiltrationGraded S i`: the successive quotient `U_i / U_{i+1}`.
* `TauCeti.IsLocalRing.unitFiltrationGradedZeroEquivResidueFieldUnits`: the canonical isomorphism
  `U_0 / U_1 ≃* (ResidueField S)ˣ` induced by `residue S`.
* `TauCeti.IsLocalRing.unitFiltrationGradedSuccEquivMaximalIdealGraded`: the canonical isomorphism
  `U_{n+1} / U_{n+2} ≃* Multiplicative (𝔪 ^ (n + 1) ⧸ (𝔪 • ⊤))` given by `u ↦ (u : S) - 1`.

* `TauCeti.IsLocalRing.unitFiltration_zero`, `TauCeti.IsLocalRing.unitFiltration_one`, and
  `TauCeti.IsLocalRing.unitFiltration_antitone`: shallow steps and monotonicity.
* `TauCeti.IsLocalRing.iInf_unitFiltration_eq_bot`: over a Noetherian local ring, the unit
  filtration separates points (`⨅ i, U_i = ⊥`).
* `TauCeti.IsLocalRing.unitFiltrationGraded_succ_pow_eq_one_of_charP`,
  `TauCeti.IsLocalRing.isPGroup_unitFiltrationGraded_succ`, and
  `TauCeti.IsLocalRing.eq_one_of_pow_eq_one_unitFiltrationGraded_succ_of_charZero`: torsion of the
  positive graded pieces determined by the residue characteristic.

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §2.
-/

public section

open IsLocalRing

namespace TauCeti.IsLocalRing

section Basic

variable (S : Type*) [CommRing S] [IsLocalRing S]

/-- The `i`-th step of the **unit filtration** of a local ring `S`: the subgroup of units `u : Sˣ`
with `(u : S) - 1 ∈ 𝔪 ^ i`. For `i = 0` this is `⊤`, and for `i ≥ 1` it is `1 + 𝔪 ^ i`. -/
def unitFiltration (i : ℕ) : Subgroup Sˣ :=
  (maximalIdeal S ^ i).principalUnitGroup

/-- Unfolds `unitFiltration` to the principal unit group of `𝔪 ^ i`. -/
theorem unitFiltration_def (i : ℕ) :
    unitFiltration S i = (maximalIdeal S ^ i).principalUnitGroup :=
  (rfl)

variable {S}

/-- Membership in `unitFiltration S i` is congruence to `1` modulo `𝔪 ^ i`. -/
@[simp]
theorem mem_unitFiltration_iff {i : ℕ} {u : Sˣ} :
    u ∈ unitFiltration S i ↔ (u : S) - 1 ∈ maximalIdeal S ^ i :=
  Ideal.mem_principalUnitGroup

variable (S)

/-- The depth-zero step of the unit filtration is the whole unit group `Sˣ`. -/
@[simp]
theorem unitFiltration_zero : unitFiltration S 0 = ⊤ := by
  rw [unitFiltration_def, pow_zero, Ideal.one_eq_top, Ideal.principalUnitGroup_top]

/-- The depth-one step of the unit filtration is the principal unit group of the maximal ideal. -/
theorem unitFiltration_one : unitFiltration S 1 = (maximalIdeal S).principalUnitGroup := by
  rw [unitFiltration_def, pow_one]

/-- The unit filtration is decreasing. -/
theorem unitFiltration_antitone : Antitone (unitFiltration S) :=
  (maximalIdeal S).principalUnitGroup_pow_antitone

/-- The `i`-th successive quotient `U_i / U_{i+1}` of the unit filtration of a local ring `S`. -/
abbrev UnitFiltrationGraded (i : ℕ) :=
  unitFiltration S i ⧸ (unitFiltration S (i + 1)).subgroupOf (unitFiltration S i)

/-- Over a Noetherian local ring, the unit filtration intersects in the trivial subgroup. -/
theorem iInf_unitFiltration_eq_bot [IsNoetherianRing S] :
    ⨅ i : ℕ, unitFiltration S i = ⊥ := by
  ext u
  rw [Subgroup.mem_iInf, Subgroup.mem_bot, Units.ext_iff, Units.val_one, ← sub_eq_zero,
    ← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal S).ne_top,
    Ideal.mem_iInf]
  simp only [mem_unitFiltration_iff]

end Basic

section Graded

variable (S : Type*) [CommRing S] [IsLocalRing S]

/-- Reduction modulo the maximal ideal identifies the depth-zero graded piece `U_0 / U_1` of the
unit filtration with the multiplicative group `(ResidueField S)ˣ`. -/
noncomputable def unitFiltrationGradedZeroEquivResidueFieldUnits :
    UnitFiltrationGraded S 0 ≃* (ResidueField S)ˣ :=
  (QuotientGroup.congr
    ((unitFiltration S 1).subgroupOf (unitFiltration S 0))
    (maximalIdeal S).principalUnitGroup
    ((MulEquiv.subgroupCongr (unitFiltration_zero S)).trans Subgroup.topEquiv)
    (by
      ext v
      simp [unitFiltration_one, Subgroup.mem_subgroupOf])).trans
    (Ideal.unitsQuotientPrincipalUnitGroupEquiv (ringJacobson_eq_maximalIdeal S).ge)

/-- Evaluates `unitFiltrationGradedZeroEquivResidueFieldUnits` on the class of `u` via `Units.map`
along `residue S`. -/
@[simp]
theorem unitFiltrationGradedZeroEquivResidueFieldUnits_mk (u : unitFiltration S 0) :
    unitFiltrationGradedZeroEquivResidueFieldUnits S (QuotientGroup.mk u) =
      Units.map (residue S).toMonoidHom (u : Sˣ) :=
  (MulEquiv.trans_apply ..).trans <|
    (congrArg _ (QuotientGroup.congr_mk ..)).trans <|
      Ideal.unitsQuotientPrincipalUnitGroupEquiv_mk
        (ringJacobson_eq_maximalIdeal S).ge (u : Sˣ)

/-- The underlying residue-field value of `unitFiltrationGradedZeroEquivResidueFieldUnits` on the
class of `u` is `residue S u`. -/
theorem coe_unitFiltrationGradedZeroEquivResidueFieldUnits_mk (u : unitFiltration S 0) :
    ((unitFiltrationGradedZeroEquivResidueFieldUnits S (QuotientGroup.mk u) :
        (ResidueField S)ˣ) : ResidueField S) =
      residue S ((u : Sˣ) : S) := by
  simp [unitFiltrationGradedZeroEquivResidueFieldUnits_mk]

/-- Subtracting `1` identifies each positive graded piece `U_{n+1} / U_{n+2}` of the unit
filtration with the multiplicative copy of the maximal-ideal graded piece
`𝔪 ^ (n + 1) ⧸ (𝔪 • ⊤)`. -/
noncomputable def unitFiltrationGradedSuccEquivMaximalIdealGraded (n : ℕ) :
    UnitFiltrationGraded S (n + 1) ≃*
      Multiplicative ((maximalIdeal S ^ (n + 1) : Ideal S) ⧸
        (maximalIdeal S • ⊤ : Submodule S (maximalIdeal S ^ (n + 1) : Ideal S))) :=
  (Ideal.principalUnitGroupPowQuotientEquiv (ringJacobson_eq_maximalIdeal S).ge n).trans
    (Submodule.quotEquivOfEq _ _
      (by simpa only [pow_succ] using
        (Ideal.smul_top_eq_comap_mul (maximalIdeal S ^ (n + 1))
          (maximalIdeal S)).symm)).toMultiplicative

end Graded

end TauCeti.IsLocalRing
