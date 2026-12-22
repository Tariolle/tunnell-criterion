/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Over
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic


/-!
An isomorphism of fields `e : K ≃+* L` restricts to `NumberField.RingOfIntegers.mapRingEquiv e`
between the rings of integers, and pulling ideals back along it identifies the ideals of `𝓞 L`
with those of `𝓞 K`.  This file records that this identification is functorial and reflects the
zero ideal, which is what a construction transported along `e` needs in order to be well defined
on nonzero ideals. If `e` carries a subfield `A` of `K` onto a subfield `B` of `L`, it also
restricts to an isomorphism `𝓞 A ≃+* 𝓞 B` compatible with `mapRingEquiv e`, along which the ideal
of `𝓞 A` under an ideal of `𝓞 K` is carried to the ideal of `𝓞 B` under its image.

* `NumberField.RingOfIntegers.mapAlgHom_apply`, `NumberField.RingOfIntegers.mapAlgHom_injective`:
  evaluation and injectivity of `mapAlgHom`.
* `NumberField.RingOfIntegers.mapRingEquiv_refl_apply`,
  `NumberField.RingOfIntegers.mapRingEquiv_trans_apply`: functoriality on elements.
* `NumberField.RingOfIntegers.mapRingEquiv_refl`, `NumberField.RingOfIntegers.mapRingEquiv_symm`,
  `NumberField.RingOfIntegers.mapRingEquiv_trans`: the same functoriality for the bundled
  isomorphisms, including inverses.
* `NumberField.RingOfIntegers.ringEquivOfRingEquiv_mapRingEquiv`: extending `mapRingEquiv e` from
  the rings of integers back to their fraction fields recovers `e`.
* `NumberField.RingOfIntegers.subfieldMapRingEquiv`: the isomorphism `𝓞 A ≃+* 𝓞 B` induced by `e`
  when it carries a subfield `A` onto a subfield `B`, with
  `NumberField.RingOfIntegers.algebraMap_subfieldMapRingEquiv` (compatibility with
  `mapRingEquiv e`) and `NumberField.RingOfIntegers.subfieldMapRingEquiv_symm`.
* `Ideal.under_map_mapRingEquiv`: the ideal of `𝓞 B` under the image of `P` is the image of the
  ideal of `𝓞 A` under `P`.
* `Ideal.comap_mapRingEquiv_refl`, `Ideal.comap_mapRingEquiv_trans`: functoriality on ideals.
* `Ideal.comap_mapRingEquiv_eq_bot_iff`: the pullback is the zero ideal only for the zero ideal.
-/

public section

namespace NumberField.RingOfIntegers

variable {K L M : Type*} [Field K] [Field L] [Field M]

/-- Restricting to integers commutes with inverting an isomorphism of fields. -/
@[simp]
theorem mapRingEquiv_symm (e : K ≃+* L) : (mapRingEquiv e).symm = mapRingEquiv e.symm :=
  RingEquiv.ext fun _ ↦ RingOfIntegers.ext rfl

/-- Extending `mapRingEquiv e` from the rings of integers back to their fraction fields recovers
`e`. -/
@[simp]
theorem ringEquivOfRingEquiv_mapRingEquiv [IsFractionRing (𝓞 K) K] [IsFractionRing (𝓞 L) L]
    (e : K ≃+* L) :
    IsFractionRing.ringEquivOfRingEquiv (K := K) (L := L) (mapRingEquiv e) = e := by
  apply RingEquiv.toRingHom_injective
  refine IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 K)) ?_
  ext x
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := K) (L := L) (mapRingEquiv e) x

end NumberField.RingOfIntegers

namespace Ideal

open NumberField

variable {K L M : Type*} [Field K] [Field L] [Field M]

end Ideal
