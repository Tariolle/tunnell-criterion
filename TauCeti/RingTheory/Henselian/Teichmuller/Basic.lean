/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
public import TauCeti.RingTheory.RootsOfUnity.Finite
public import TauCeti.RingTheory.RootsOfUnity.Henselian
public import TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.GroupTheory.OrderOfElement.Basic
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
Let `R` be a Henselian local ring whose residue field `k` is finite, of cardinality `q`. Reduction
`Rˣ → kˣ` identifies the `(q - 1)`-st roots of unity on both sides, because `q - 1` is a
unit in `R`. Since every unit of `k` is a `(q - 1)`-st root of unity, the inverse equivalence gives
the *Teichmüller lift* `teichmuller R : kˣ →* Rˣ`.

Thus this construction reuses the general Henselian roots-of-unity equivalence. Its public
characterization says that the lift of `x` is the unique `(q - 1)`-st root of unity reducing to
`x`; in particular its image is exactly `μ_{q-1}(R)`, and it is the *only* multiplicative section
of reduction.

Since the lift is a section of reduction, `Rˣ` is the internal direct product of `μ_{q-1}(R)`
and the kernel `1 + 𝔪` of reduction on units, the *principal units*: this is the Teichmüller
splitting `Rˣ ≃* μ_{q-1}(R) × (1 + 𝔪)`, whose inverse is multiplication.

A ring `R` that is moreover integrally closed in an `R`-algebra `A` has the same `(q - 1)`-st
roots of unity as `A`, since roots of unity are integral. This gives the corresponding
identification `μ_{q-1}(A) ≃* kˣ`; the case of a fraction ring of `R` is the one used for local
fields.

* `TauCeti.teichmuller`: the Teichmüller lift `kˣ →* Rˣ`.
* `TauCeti.teichmuller_eq_iff`: the characterization of its values.
* `TauCeti.eq_teichmuller`: it is the only multiplicative section of reduction.
* `TauCeti.range_teichmuller`: its image is exactly `μ_{q-1}(R)`.
* `TauCeti.teichmuller_neg_one`: for odd `q` it sends `-1` to `-1`.
* `TauCeti.unitsMap_teichmuller`: it is natural along local homomorphisms.
* `TauCeti.rootsOfUnityMulEquivUnitsResidueField`: reduction is an isomorphism `μ_{q-1}(R) ≃* kˣ`.
* `TauCeti.isComplement'_rootsOfUnity_ker_unitsMap_residue`,
  `TauCeti.unitsMulEquivRootsOfUnityProdKerResidue`: the Teichmüller splitting
  `Rˣ ≃* μ_{q-1}(R) × (1 + 𝔪)`.
* `TauCeti.rootsOfUnityAlgebraMulEquivUnitsResidueField`: if `R` is integrally closed in an
  `R`-algebra `A`, then `μ_{q-1}(A) ≃* kˣ`.

* J.-P. Serre, *Corps Locaux*, II §4.
* J. Neukirch, *Algebraic Number Theory*, II §5.
-/

public section

noncomputable section

namespace TauCeti

open IsLocalRing

variable (R : Type*) [CommRing R] [HenselianLocalRing R] [Finite (ResidueField R)]

/-- A finite field has at least two elements, so the exponent `q - 1` is nonzero. -/
theorem card_residueField_sub_one_ne_zero : Nat.card (ResidueField R) - 1 ≠ 0 :=
  Nat.sub_ne_zero_of_lt Finite.one_lt_card

private theorem isUnit_card_residueField_sub_one :
    IsUnit ((Nat.card (ResidueField R) - 1 : ℕ) : R) := by
  rw [← residue_ne_zero_iff_isUnit, map_natCast,
    TauCeti.natCast_natCard_sub_one_eq_neg_one, neg_ne_zero]
  exact one_ne_zero

/-- Reduction identifies the `(q - 1)`-st roots of unity of `R` with the units of its residue
field. -/
noncomputable def rootsOfUnityMulEquivUnitsResidueField :
    rootsOfUnity (Nat.card (ResidueField R) - 1) R ≃* (ResidueField R)ˣ :=
  (rootsOfUnityEquivResidueField (isUnit_card_residueField_sub_one R)).trans
    (rootsOfUnityEquivUnits (ResidueField R))

@[simp] theorem coe_rootsOfUnityMulEquivUnitsResidueField
    (u : rootsOfUnity (Nat.card (ResidueField R) - 1) R) :
    (rootsOfUnityMulEquivUnitsResidueField R u : ResidueField R) = residue R (u : Rˣ) := by
  rw [rootsOfUnityMulEquivUnitsResidueField, MulEquiv.trans_apply, rootsOfUnityEquivUnits_apply]
  exact coe_rootsOfUnityEquivResidueField _ u

/-- The **Teichmüller lift** of a Henselian local ring `R` with finite residue field `k` of
cardinality `q`: the multiplicative section of reduction that sends `x` to the unique
`(q - 1)`-st root of unity above `x`. -/
noncomputable def teichmuller : (ResidueField R)ˣ →* Rˣ :=
  (rootsOfUnity (Nat.card (ResidueField R) - 1) R).subtype.comp
    (rootsOfUnityMulEquivUnitsResidueField R).symm.toMonoidHom

/-- The Teichmüller lift is the inverse of the roots-of-unity equivalence, read in `Rˣ`. This
unfolds the definition of `teichmuller`; stating it once lets the proofs below work with the
equivalence. -/
@[simp] theorem rootsOfUnityMulEquivUnitsResidueField_symm_apply (x : (ResidueField R)ˣ) :
    ((rootsOfUnityMulEquivUnitsResidueField R).symm x : Rˣ) = teichmuller R x := by
  rw [teichmuller, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.subtype_apply]

/-- The Teichmüller lift is a section of reduction. -/
@[simp] theorem residue_teichmuller (x : (ResidueField R)ˣ) :
    residue R (teichmuller R x : R) = x := by
  rw [← rootsOfUnityMulEquivUnitsResidueField_symm_apply,
    ← coe_rootsOfUnityMulEquivUnitsResidueField, MulEquiv.apply_symm_apply]

section Naturality

variable {R} {S : Type*} [CommRing S] [HenselianLocalRing S] [Finite (ResidueField S)]

end Naturality

/-! ### The Teichmüller splitting of the unit group

The Teichmüller lift is a section of reduction `Rˣ → kˣ`, so `Rˣ` is the internal direct product
of `μ_{q-1}(R)`, the image of the lift, and the kernel `1 + 𝔪` of reduction on units, the
*principal units*. -/

section Splitting

end Splitting

section IsIntegrallyClosedIn

variable (A : Type*) [CommRing A] [Algebra R A] [IsIntegrallyClosedIn R A]

/-- If `R` is integrally closed in an `R`-algebra `A`, reduction identifies `μ_{q-1}(A)` with
the unit group of the residue field: the roots of unity of `A` are integral over `R`, hence
already lie in `R`. -/
noncomputable def rootsOfUnityAlgebraMulEquivUnitsResidueField :
    rootsOfUnity (Nat.card (ResidueField R) - 1) A ≃* (ResidueField R)ˣ :=
  haveI : NeZero (Nat.card (ResidueField R) - 1) := ⟨card_residueField_sub_one_ne_zero R⟩
  (rootsOfUnityMulEquiv R A _).symm.trans (rootsOfUnityMulEquivUnitsResidueField R)

@[simp] theorem rootsOfUnityAlgebraMulEquivUnitsResidueField_symm_apply
    (x : (ResidueField R)ˣ) :
    (((rootsOfUnityAlgebraMulEquivUnitsResidueField R A).symm x : Aˣ) : A) =
      algebraMap R A (teichmuller R x : R) := by
  have : NeZero (Nat.card (ResidueField R) - 1) := ⟨card_residueField_sub_one_ne_zero R⟩
  simp [rootsOfUnityAlgebraMulEquivUnitsResidueField]

end IsIntegrallyClosedIn

end TauCeti
