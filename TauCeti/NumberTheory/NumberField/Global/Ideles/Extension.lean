/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Extension
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Extension
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree
public import TauCeti.NumberTheory.LocalField.Norm.Basic
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Extension of adeles induces a continuous homomorphism on units, with the units topology,
and carries principal ideles to principal ideles. It therefore descends to idele classes.
For integral extensions of Dedekind domains, `IdeleGroup'.toFiniteIdele_unitsMap_adeleExtension`
shows that taking the finite component commutes with extension on units, using
`NumberField.adeleExtension_snd`.

The number-field maps on ideles and idele classes compose in towers and raise the global norm
to the field degree. This is extension
of scalars, not the norm map in the opposite direction.

The norm formula combines the local degree formulas for finite and infinite completions,
regrouping the local factors by the place below. In particular, a complex place above a real
place contributes degree two. No Galois hypothesis is used.

An idele or idele class concentrated at a single finite or infinite place extends to the product
over the places above it of the single-place elements carrying the images of the local component
(`ideleExtension_ofAdicCompletion`, `ideleClassExtension_ofAdicCompletion`,
`ideleExtension_ofCompletion`, `ideleClassExtension_ofCompletion`).

* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Chapter VI, §1.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped AdicCompletionExtension
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace NumberField.IdeleGroup'

variable {R K B L : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing B] [IsDedekindDomain B] [Algebra R B] [Algebra.IsIntegral R B]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [Algebra B L] [IsFractionRing B L]
  [IsScalarTower R B L]

end NumberField.IdeleGroup'

namespace TauCeti.GlobalNumberFields

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- Extension of ideles along a number-field extension, induced by extension of adeles. -/
def ideleExtension : IdeleGroup' (𝓞 K) K →* IdeleGroup' (𝓞 L) L :=
  Units.map (NumberField.adeleExtension (𝓞 K) K (𝓞 L) L).toMonoidHom

/-- The underlying adele of the extended idele is the extended adele. -/
@[simp]
theorem coe_ideleExtension (x : IdeleGroup' (𝓞 K) K) :
    (ideleExtension K L x : AdeleRing' (𝓞 L) L) =
      NumberField.adeleExtension (𝓞 K) K (𝓞 L) L x :=
  (rfl)

/-- Extension carries a principal idele to the principal idele of the same element in `L`. -/
@[simp]
theorem ideleExtension_unitEmbedding (x : Kˣ) :
    ideleExtension K L (IdeleGroup'.unitEmbedding (𝓞 K) K x) =
      IdeleGroup'.unitEmbedding (𝓞 L) L (Units.map (algebraMap K L).toMonoidHom x) := by
  apply Units.ext
  simp

/-- Extension of ideles composes in a tower. -/
@[simp]
theorem ideleExtension_comp (M : Type*) [Field M] [NumberField M] [Algebra L M]
    [Algebra K M] [IsScalarTower K L M] :
    (ideleExtension L M).comp (ideleExtension K L) = ideleExtension K M := by
  unfold ideleExtension
  rw [← Units.map_comp]
  exact congrArg (fun f ↦ Units.map f.toMonoidHom)
    (NumberField.adeleExtension_comp (𝓞 K) K (𝓞 L) L (𝓞 M) M)

variable {K L}

variable (K L)

/-- Extension sends the principal subgroup into the principal subgroup. -/
theorem principalSubgroup_le_comap_ideleExtension :
    IdeleGroup'.principalSubgroup (𝓞 K) K ≤
      (IdeleGroup'.principalSubgroup (𝓞 L) L).comap (ideleExtension K L) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨Units.map (algebraMap K L).toMonoidHom x, (ideleExtension_unitEmbedding K L x).symm⟩

/-- The map on idele classes induced by extension of ideles. -/
def ideleClassExtension : IdeleClassGroup' (𝓞 K) K →* IdeleClassGroup' (𝓞 L) L :=
  QuotientGroup.map _ _ (ideleExtension K L) (principalSubgroup_le_comap_ideleExtension K L)

/-- On an idele class, extension is represented by the extended idele. -/
@[simp]
theorem ideleClassExtension_mk (x : IdeleGroup' (𝓞 K) K) :
    ideleClassExtension K L (x : IdeleClassGroup' (𝓞 K) K) =
      (ideleExtension K L x : IdeleClassGroup' (𝓞 L) L) :=
  (rfl)

variable {K L}

/-! ### Extension of ideles and idele classes concentrated at a single place -/

variable (K L)

end TauCeti.GlobalNumberFields
