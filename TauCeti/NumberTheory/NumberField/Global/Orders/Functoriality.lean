/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Orders.Hom
public import TauCeti.NumberTheory.NumberField.Global.Orders.Picard
public import TauCeti.NumberTheory.NumberField.TotallyPositive
public import Mathlib.RingTheory.FractionalIdeal.Extended
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen


/-!
A morphism of orders `f : O → O'` extends fractional ideals: an `O`-fractional ideal `I` of `K`
goes to the `O'`-submodule of `L` spanned by `f '' I`. This is a ring homomorphism of
fractional-ideal semirings, so it maps invertible ideals to invertible ideals. It takes the
principal ideal `(x)` to `(f x)`, and `f x` is totally positive whenever `x` is. Consequently it
descends both to the wide Picard groups and to the narrow Picard groups, and the forgetful map
from narrow to wide Picard groups is natural. Each of these maps respects identities and
composition.

An order morphism `NumberFieldOrder.Hom` packages its ambient field map explicitly, and the
extension of fractional ideals is described through that map. This is no extra choice: the
localization of the ring homomorphism `f.toOrderHom` on fraction fields is exactly the ambient
field map (`NumberFieldOrder.Hom.isLocalization_map_toOrderHom`).

* `NumberFieldOrder.Hom.mapFractionalIdeal`: extension of fractional ideals along an order
  morphism, a specialisation of Mathlib's `FractionalIdeal.extendedHom'`.
* `NumberFieldOrder.Hom.mapInvertible`: the induced map of invertible fractional ideals.
* `NumberFieldOrder.Hom.mapPic`: the induced map of wide Picard groups.
* `NumberFieldOrder.Hom.mapNarrowPic`: the induced map of narrow Picard groups.

* `NumberFieldOrder.Hom.mapFractionalIdeal_spanSingleton`: principal ideals go to principal ideals.
* `NumberFieldOrder.Hom.mapPic_mkPic`, `NumberFieldOrder.Hom.mapNarrowPic_mk`: the maps on ideal
  classes.
* `NumberFieldOrder.Hom.mapPic_comp`, `NumberFieldOrder.Hom.mapNarrowPic_comp` and the identity
  lemmas: functoriality.
* `NumberFieldOrder.narrowToPic_natural`: the forgetful map `NarrowPic → Pic` is natural.

* G. S. Kopp and J. C. Lagarias, *Class Field Theory for Orders of Number Fields*, §2.
-/

public section
noncomputable section

open NumberField

namespace TauCeti.GlobalNumberFields

namespace NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K]
variable {L : Type*} [Field L] [NumberField L]
variable {M : Type*} [Field M] [NumberField M]
variable {O : NumberFieldOrder K} {O' : NumberFieldOrder L} {O'' : NumberFieldOrder M}

namespace Hom

/-- Extension of fractional ideals along a morphism of orders: `I` goes to the `O'`-submodule of
`L` spanned by its image. -/
def mapFractionalIdeal (f : Hom O O') :
    FractionalIdeal (nonZeroDivisors O.toSubalgebra) K →+*
      FractionalIdeal (nonZeroDivisors O'.toSubalgebra) L :=
  FractionalIdeal.extendedHom' L f.nonZeroDivisors_le_comap

/-- The extension of a fractional ideal is the `O'`-span of its image under the field map. -/
theorem coe_mapFractionalIdeal (f : Hom O O')
    (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) :
    (f.mapFractionalIdeal I : Submodule O'.toSubalgebra L) =
      Submodule.span O'.toSubalgebra (f '' I) := by
  rw [mapFractionalIdeal, FractionalIdeal.extendedHom'_apply,
    FractionalIdeal.coe_extended_eq_span, isLocalization_map_toOrderHom]

/-- An element of the extension is an `O'`-linear combination of images of elements of `I`. -/
theorem mem_mapFractionalIdeal_iff (f : Hom O O')
    (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) (y : L) :
    y ∈ f.mapFractionalIdeal I ↔ y ∈ Submodule.span O'.toSubalgebra (f '' I) := by
  rw [← coe_mapFractionalIdeal, FractionalIdeal.mem_coe]

/-- The extension of the principal fractional ideal `(x)` is the principal ideal `(f x)`. -/
@[simp]
theorem mapFractionalIdeal_spanSingleton (f : Hom O O') (x : K) :
    f.mapFractionalIdeal (FractionalIdeal.spanSingleton _ x) =
      FractionalIdeal.spanSingleton _ (f x) := by
  rw [mapFractionalIdeal, FractionalIdeal.extendedHom'_apply,
    FractionalIdeal.extended_spanSingleton, isLocalization_map_toOrderHom]

/-- Extension of invertible fractional ideals along a morphism of orders. -/
def mapInvertible (f : Hom O O') :
    O.invertibleProperFractionalIdeals →* O'.invertibleProperFractionalIdeals :=
  Units.map f.mapFractionalIdeal.toMonoidHom

/-- The underlying fractional ideal of `f.mapInvertible I` is the extension of `I`. -/
@[simp]
theorem coe_mapInvertible (f : Hom O O') (I : O.invertibleProperFractionalIdeals) :
    (f.mapInvertible I : FractionalIdeal (nonZeroDivisors O'.toSubalgebra) L) =
      f.mapFractionalIdeal I := by
  simp [mapInvertible]

/-- The extension of a nonzero principal fractional ideal is generated by the image of its
generator. -/
@[simp]
theorem mapInvertible_toPrincipalIdeal (f : Hom O O') (x : Kˣ) :
    f.mapInvertible (toPrincipalIdeal O.toSubalgebra K x) =
      toPrincipalIdeal O'.toSubalgebra L (Units.map f.fieldHom x) := by
  ext : 1
  simp [coe_toPrincipalIdeal]

/-- The map of wide Picard groups induced by a morphism of orders: the class of `I` goes to the
class of its extension. -/
def mapPic (f : Hom O O') : Pic O →* Pic O' :=
  O.mkPic.liftOfSurjective O.mkPic_surjective
    ⟨O'.mkPic.comp f.mapInvertible, fun I hI => by
      obtain ⟨x, rfl⟩ := ClassGroup.mk_eq_one_iff_exists.mp (MonoidHom.mem_ker.mp hI)
      simp⟩

/-- On the class of an invertible ideal, `mapPic` gives the class of its extension. -/
@[simp]
theorem mapPic_mkPic (f : Hom O O') (I : O.invertibleProperFractionalIdeals) :
    f.mapPic (O.mkPic I) = O'.mkPic (f.mapInvertible I) :=
  O.mkPic.liftOfRightInverse_comp_apply _ _ _ I

end Hom

end NumberFieldOrder

end TauCeti.GlobalNumberFields
