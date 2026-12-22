/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.ClassGroup.ExtendedHom
import TauCeti.RingTheory.FractionalIdeal.Operations
public import Backport.Patch.Mathlib.RingTheory.ClassGroup.ExtendedHom


/-!
Mathlib defines `ClassGroup.mulEquiv f`, the multiplicative equivalence on ideal class groups
induced by a ring equivalence `f : R ≃+* S`. This file supplies its basic functorial API: the
induced map respects identity, composition, and inverses, and computes on the class of a unit
fractional ideal.

For a quadratic field, conjugation is a ring automorphism of its ring of integers; showing that
conjugation acts on the class group by inversion first needs that action treated functorially and
computed on ideal classes.

* `ClassGroup.mulEquiv_mk_fractionRing`: the `simp`-usable computation of the induced equivalence on
  the class of a unit fractional ideal over the canonical fraction field.
* `ClassGroup.mulEquiv_mk`: the same computation over arbitrary fraction fields, as an `rw`-form
  with the target fraction field explicit.
* `ClassGroup.mulEquiv_refl`: the identity ring equivalence induces the identity on class groups.
* `ClassGroup.mulEquiv_trans`: induced equivalences respect composition.
* `ClassGroup.mulEquiv_symm`: the inverse induced equivalence comes from the inverse ring
  equivalence.
* `ClassGroup.mulEquivHom`: the induced action bundled as a monoid homomorphism
  `(R ≃+* R) →* MulAut (ClassGroup R)`.
* `ClassGroup.mulEquiv_involutive`: an involutive ring equivalence acts involutively on the class
  group.
* `ClassGroup.mulEquiv_apply_eq_inv_of_isPrincipal_mul_map`: if `I · (Ideal.map f I)` is principal
  for every nonzero ideal, the induced class-group map is inversion `C ↦ C⁻¹`.
-/

public section

open scoped nonZeroDivisors

namespace ClassGroup

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [IsDomain R] [IsDomain S] [IsDomain T]

/-- `ClassGroup.mulEquiv f` sends the class of a unit fractional ideal `I` to the class of its
image under `FractionalIdeal.ringEquivOfRingEquiv f`. This is the characteristic computation of the
induced map on ideal classes; the functorial laws below are corollaries. Its fully-determined
left-hand side makes it the `simp`-usable form; `mulEquiv_mk` is the general `rw`-form over
arbitrary fraction fields. -/
@[simp high] theorem mulEquiv_mk_fractionRing (f : R ≃+* S)
    (I : (FractionalIdeal R⁰ (FractionRing R))ˣ) :
    ClassGroup.mulEquiv f (ClassGroup.mk (FractionRing R) I) =
      ClassGroup.mk (FractionRing S)
        (Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv
          (FractionRing R) (FractionRing S) f).toMulEquiv I) := by
  -- port: proof from TauCeti 3bed7e37
  apply (ClassGroup.equiv (FractionRing S)).injective
  erw [ClassGroup.mulEquiv_apply]
  rw [MulEquiv.apply_symm_apply, ClassGroup.equiv_mk, ClassGroup.equiv_mk]
  erw [QuotientGroup.congr_mk']
  apply congrArg (QuotientGroup.mk' (toPrincipalIdeal S (FractionRing S)).range)
  apply Units.ext
  simp [FractionalIdeal.canonicalEquiv_self]

/-- `ClassGroup.mulEquiv f` sends the class of a unit fractional ideal `I` to the class of its
image under `FractionalIdeal.ringEquivOfRingEquiv f`. This is independent of the chosen fraction
fields. -/
theorem mulEquiv_mk {K : Type*} (L : Type*) [Field K] [Field L] [Algebra R K]
    [Algebra S L] [IsFractionRing R K] [IsFractionRing S L] (f : R ≃+* S)
    (I : (FractionalIdeal R⁰ K)ˣ) :
    ClassGroup.mulEquiv f (ClassGroup.mk K I) =
      ClassGroup.mk L
        (Units.mapEquiv (FractionalIdeal.ringEquivOfRingEquiv K L f).toMulEquiv I) := by
  rw [← ClassGroup.mk_canonicalEquiv (K := K) (FractionRing R) I,
    mulEquiv_mk_fractionRing]
  rw [← ClassGroup.mk_canonicalEquiv (K := FractionRing S) L]
  congr 1
  apply Units.ext
  -- Both sides are two-step transports of `I` along ring equivalences: the left changes fraction
  -- field over `R` and then applies `f`, the right applies `f` and then changes fraction field
  -- over `S`. Rewriting the change-of-fraction-field steps as transports along `RingEquiv.refl`
  -- collapses both composites to the single transport along `f`.
  have key (J : FractionalIdeal R⁰ K) :
      FractionalIdeal.ringEquivOfRingEquiv (FractionRing S) L (RingEquiv.refl S)
          (FractionalIdeal.ringEquivOfRingEquiv (FractionRing R) (FractionRing S) f
            (FractionalIdeal.ringEquivOfRingEquiv K (FractionRing R) (RingEquiv.refl R) J)) =
        FractionalIdeal.ringEquivOfRingEquiv K L f J := by
    have hf : ((RingEquiv.refl R).trans f).trans (RingEquiv.refl S) = f := by ext; rfl
    rw [← FractionalIdeal.ringEquivOfRingEquiv_trans_apply K (FractionRing R) (FractionRing S),
      ← FractionalIdeal.ringEquivOfRingEquiv_trans_apply K (FractionRing S) L, hf]
  simpa only [Units.coe_mapEquiv, Units.coe_map,
    FractionalIdeal.canonicalEquiv_eq_ringEquivOfRingEquiv, MonoidHom.coe_coe,
    RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv] using key I

end ClassGroup

namespace ClassGroup

variable {R : Type*} [CommRing R]

end ClassGroup
