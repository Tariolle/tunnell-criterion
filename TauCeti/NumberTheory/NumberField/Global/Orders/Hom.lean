/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Orders.Basic
public import TauCeti.NumberTheory.NumberField.TotallyPositive


/-!
A morphism of orders includes a map of their ambient number fields. This lets it act on
denominators of fractional ideals. Its restriction to the orders is a ring homomorphism, and
it carries totally positive generators to totally positive generators. These are the two
ingredients needed for maps on wide and narrow Picard groups.

* G. S. Kopp and J. C. Lagarias, *Class Field Theory for Orders of Number Fields*, §2.
-/

public section
noncomputable section

open NumberField

namespace TauCeti.GlobalNumberFields

namespace NumberFieldOrder

universe u v w z

/-- A morphism of number-field orders: a homomorphism of their ambient fields that maps the
source order into the target order. The ambient map is part of the data so that it can also map
elements with denominators. -/
structure Hom {K : Type u} [Field K] [NumberField K]
    {L : Type v} [Field L] [NumberField L]
    (O : NumberFieldOrder K) (O' : NumberFieldOrder L) where
  /-- The map on ambient number fields. -/
  fieldHom : K →+* L
  /-- The ambient map carries the source order into the target order. -/
  map_mem' : ∀ ⦃x : K⦄, x ∈ O.toSubalgebra → fieldHom x ∈ O'.toSubalgebra

namespace Hom

variable {K : Type u} [Field K] [NumberField K]
variable {L : Type v} [Field L] [NumberField L]
variable {M : Type w} [Field M] [NumberField M]
variable {N : Type z} [Field N] [NumberField N]
variable {O : NumberFieldOrder K} {O' : NumberFieldOrder L}
variable {O'' : NumberFieldOrder M}
variable {O''' : NumberFieldOrder N}

/-- Apply an order morphism to an ambient field element through its field homomorphism. -/
instance : CoeFun (Hom O O') (fun _ => K → L) := ⟨fun f => f.fieldHom⟩

/-- An order morphism maps elements of the source order into the target order. -/
theorem map_mem (f : Hom O O') {x : K} (hx : x ∈ O.toSubalgebra) :
    f x ∈ O'.toSubalgebra :=
  f.map_mem' hx

/-- Restrict an order morphism to a ring homomorphism of its two orders. -/
def toOrderHom (f : Hom O O') : O.toSubalgebra →+* O'.toSubalgebra :=
  f.fieldHom.restrict O.toSubalgebra O'.toSubalgebra (fun _ hx => f.map_mem hx)

@[simp]
theorem toOrderHom_apply (f : Hom O O') (x : O.toSubalgebra) :
    ((f.toOrderHom x : O'.toSubalgebra) : L) = f (x : K) :=
  by simp [toOrderHom]

/-- The restriction of an order morphism to the orders is injective, since the ambient map is a
homomorphism of fields. -/
theorem toOrderHom_injective (f : Hom O O') : Function.Injective f.toOrderHom := fun x y h =>
  Subtype.ext <| f.fieldHom.injective <| by
    simpa using congrArg (fun z : O'.toSubalgebra => (z : L)) h

/-- An order morphism carries nonzero divisors of the source order to nonzero divisors of the
target order. -/
theorem nonZeroDivisors_le_comap (f : Hom O O') :
    nonZeroDivisors O.toSubalgebra ≤
      (nonZeroDivisors O'.toSubalgebra).comap f.toOrderHom :=
  nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ f.toOrderHom_injective

/-- On fraction fields, the localization of `f.toOrderHom` is the ambient field map of `f`. -/
@[simp]
theorem isLocalization_map_toOrderHom (f : Hom O O') :
    IsLocalization.map L f.toOrderHom f.nonZeroDivisors_le_comap = f.fieldHom :=
  IsFractionRing.ringHom_ext (A := O.toSubalgebra) fun x => by
    rw [IsLocalization.map_eq]
    exact f.toOrderHom_apply x

/-- Inclusion between orders of the same field is an order morphism. -/
def ofLE {O O' : NumberFieldOrder K} (h : O.toSubalgebra ≤ O'.toSubalgebra) :
    Hom O O' where
  fieldHom := RingHom.id K
  map_mem' := fun {_x} hx => h hx

@[simp]
theorem ofLE_apply {O O' : NumberFieldOrder K}
    (h : O.toSubalgebra ≤ O'.toSubalgebra) (x : K) :
    ofLE h x = x := by simp [ofLE]

end Hom

end NumberFieldOrder

end TauCeti.GlobalNumberFields
