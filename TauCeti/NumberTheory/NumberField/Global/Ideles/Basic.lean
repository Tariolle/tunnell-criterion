/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Backport.Mathlib.NumberTheory.NumberField.AdeleRing
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Constructions
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.ULift
public import Backport.Mathlib.NumberTheory.NumberField.AdeleRing


/-!
This file records the relation between Mathlib's diagonal embeddings into the idele group and the
adele ring. In particular, principal-idele membership can be tested on the underlying adele.

It also defines the finite component `NumberField.IdeleGroup'.toFiniteIdele` of an idele, a unit of
the finite adele ring, and the idele `NumberField.IdeleGroup'.ofFiniteIdele` with a given finite
component and trivial infinite components, and its counterpart
`NumberField.IdeleGroup'.ofInfiniteIdele` with a given infinite component and trivial finite
components.  The finite component is how ideles are handed to and from the
finite-idele theory of fractional ideals: on a principal idele the finite component is the
principal finite idele of the same element. The infinite component, read in the mixed space
`ℝ^{r₁} × ℂ^{r₂}`, is the homomorphism `NumberField.IdeleGroup'.toMixedUnits`; multiplication by it
is the `ℝ`-linear automorphism `TauCeti.GlobalNumberFields.mixedSpaceMulIdele` of the mixed space,
and `TauCeti.GlobalNumberFields.continuousAddEquivMixedSpace_mul` says that reading infinite adeles
in the mixed space turns multiplication by the infinite component of an idele into it.

The coordinate maps `IsDedekindDomain.HeightOneSpectrum.ideleFiniteCoord` and
`NumberField.InfinitePlace.ideleInfiniteCoord` read the local units of an idele.
`NumberField.IdeleGroup'.ext` determines an idele by equality of all these coordinates. The
constructor `TauCeti.GlobalNumberFields.ideleOfUnits` assembles local units that are integral units
at almost every finite place; `TauCeti.GlobalNumberFields.ideleFiniteCoord_ideleOfUnits` and
`TauCeti.GlobalNumberFields.ideleInfiniteCoord_ideleOfUnits` recover those units.

The embeddings of the units of the completions, at the infinite and at the finite places, into
the idele group and the idele class group are continuous, and so are `toFiniteIdele` and
`ofFiniteIdele`.

Finally, `NumberField.IdeleGroup'.localUnitsEquiv` identifies the idele group, with its units
topology, with the product of the unit groups `K_wˣ` at the infinite places and the restricted
product of the unit groups `K_vˣ` at the finite places with respect to the local integral units
`𝒪_vˣ`, as topological groups. Its coordinates are the coordinate maps above, which are therefore
continuous, and its inverse is `TauCeti.GlobalNumberFields.ideleOfUnits`. This is the classical
description of the idele group as a restricted product over all places, and it shows that the
units topology of the adele ring is the restricted-product topology of the local unit groups.

This topology need not be the subspace topology of the adele ring: when `R` has infinitely many
height-one primes, `NumberField.IdeleGroup'.not_isEmbedding_val` shows that the inclusion of the
ideles into the adeles is not an embedding.

The idele `TauCeti.GlobalNumberFields.twoInf` is `2` at the infinite places and `1` at the finite
places. Its projection and norm lemmas describe dyadic scaling of arbitrary adeles.

* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §16.
* A. Weil, *Basic Number Theory*, Chapter IV, §3.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace

namespace NumberField.IdeleGroup'

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The finite component of an idele, a unit of the finite adele ring (a *finite idele*). -/
def toFiniteIdele : IdeleGroup' R K →* (FiniteAdeleRing R K)ˣ :=
  Units.map (MonoidHom.snd (InfiniteAdeleRing' K) (FiniteAdeleRing R K))

@[simp]
theorem coe_toFiniteIdele (x : IdeleGroup' R K) :
    (toFiniteIdele R K x : FiniteAdeleRing R K) = (x : AdeleRing' R K).2 :=
  (rfl)

/-- The finite component of a principal idele is the principal finite idele of the same
element. -/
@[simp]
theorem toFiniteIdele_unitEmbedding (x : Kˣ) :
    toFiniteIdele R K (unitEmbedding R K x) = FiniteAdeleRing.unitEmbedding R K x :=
  Units.ext (rfl)

/-- The idele with the given finite component and all infinite components equal to `1`. -/
def ofFiniteIdele : (FiniteAdeleRing R K)ˣ →* IdeleGroup' R K :=
  Units.map (MonoidHom.inr (InfiniteAdeleRing' K) (FiniteAdeleRing R K))

@[simp]
theorem coe_ofFiniteIdele (a : (FiniteAdeleRing R K)ˣ) :
    (ofFiniteIdele R K a : AdeleRing' R K) =
      ((1 : InfiniteAdeleRing' K), (a : FiniteAdeleRing R K)) :=
  (rfl)

/-- The finite component of `ofFiniteIdele R K a` is `a`. -/
@[simp]
theorem toFiniteIdele_ofFiniteIdele (a : (FiniteAdeleRing R K)ˣ) :
    toFiniteIdele R K (ofFiniteIdele R K a) = a :=
  Units.ext (rfl)

/-- The idele with the given infinite component and all finite components equal to `1`. -/
def ofInfiniteIdele : (InfiniteAdeleRing' K)ˣ →* IdeleGroup' R K :=
  Units.map (MonoidHom.inl (InfiniteAdeleRing' K) (FiniteAdeleRing R K))

@[simp]
theorem coe_ofInfiniteIdele (a : (InfiniteAdeleRing' K)ˣ) :
    (ofInfiniteIdele R K a : AdeleRing' R K) =
      ((a : InfiniteAdeleRing' K), (1 : FiniteAdeleRing R K)) :=
  (rfl)

end NumberField.IdeleGroup'

namespace NumberField.IdeleClassGroup'

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The idele class group is commutative. This instance makes commutativity available to
instance search without unfolding the quotient abbreviation. -/
instance instIsMulCommutative : IsMulCommutative (IdeleClassGroup' R K) :=
  ⟨⟨fun a b ↦ mul_comm a b⟩⟩

end NumberField.IdeleClassGroup'

/-! ### Coordinates and assembly of an idele -/

section Coordinates

variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]

/-- The coordinate of an idele at a finite place `v`, a unit of the `v`-adic completion. -/
def IsDedekindDomain.HeightOneSpectrum.ideleFiniteCoord (v : HeightOneSpectrum R) :
    IdeleGroup' R K →* (v.adicCompletion K)ˣ :=
  Units.map <| (RestrictedProduct.evalMonoidHom _ v).comp
    (MonoidHom.snd (InfiniteAdeleRing' K) (FiniteAdeleRing R K))

/-- The coordinate of an idele at an infinite place `w`, a unit of the completion at `w`. -/
def NumberField.InfinitePlace.ideleInfiniteCoord
    (w : InfinitePlace K) : IdeleGroup' R K →* w.Completion'ˣ :=
  Units.map <| (Pi.evalMonoidHom _ w).comp
    (MonoidHom.fst (InfiniteAdeleRing' K) (FiniteAdeleRing R K))

@[simp]
theorem IsDedekindDomain.HeightOneSpectrum.coe_ideleFiniteCoord
    (v : HeightOneSpectrum R) (x : IdeleGroup' R K) :
    (v.ideleFiniteCoord x : v.adicCompletion K) = (x : AdeleRing' R K).2 v :=
  (rfl)

@[simp]
theorem NumberField.InfinitePlace.coe_ideleInfiniteCoord
    (w : InfinitePlace K) (x : IdeleGroup' R K) :
    (w.ideleInfiniteCoord x : w.Completion') = (x : AdeleRing' R K).1 w :=
  (rfl)

/-- **Ideles are determined by their coordinates**: two ideles with the same coordinate at every
infinite and finite place are equal. -/
@[ext]
theorem NumberField.IdeleGroup'.ext {x y : IdeleGroup' R K}
    (hinf : ∀ w : InfinitePlace K, w.ideleInfiniteCoord x = w.ideleInfiniteCoord y)
    (hfin : ∀ v : HeightOneSpectrum R, v.ideleFiniteCoord x = v.ideleFiniteCoord y) : x = y := by
  refine Units.ext (Prod.ext (funext fun w ↦ ?_) (FiniteAdeleRing.ext K fun v ↦ ?_))
  · have h := congrArg Units.val (hinf w)
    rwa [InfinitePlace.coe_ideleInfiniteCoord, InfinitePlace.coe_ideleInfiniteCoord] at h
  · have h := congrArg Units.val (hfin v)
    rwa [HeightOneSpectrum.coe_ideleFiniteCoord, HeightOneSpectrum.coe_ideleFiniteCoord] at h

namespace TauCeti.GlobalNumberFields

/-- Assemble an idele from local units that are integral units at almost every finite place. -/
def ideleOfUnits (zi : ∀ w : InfinitePlace K, w.Completion'ˣ)
    (z : ∀ v : HeightOneSpectrum R, (v.adicCompletion K)ˣ)
    (hz : ∀ᶠ v in Filter.cofinite, z v ∈ (v.adicCompletionIntegers K).units) :
    IdeleGroup' R K :=
  MulEquiv.prodUnits.symm (MulEquiv.piUnits.symm zi, RestrictedProduct.mkUnit z hz)

/-- The finite coordinates of the idele assembled from local units are the prescribed units. -/
@[simp]
theorem ideleFiniteCoord_ideleOfUnits (zi : ∀ w : InfinitePlace K, w.Completion'ˣ)
    (z : ∀ v : HeightOneSpectrum R, (v.adicCompletion K)ˣ)
    (hz : ∀ᶠ v in Filter.cofinite, z v ∈ (v.adicCompletionIntegers K).units)
    (v : HeightOneSpectrum R) : v.ideleFiniteCoord (ideleOfUnits zi z hz) = z v := by
  apply Units.ext
  rw [HeightOneSpectrum.coe_ideleFiniteCoord]
  rfl

/-- The infinite coordinates of the idele assembled from local units are the prescribed units. -/
@[simp]
theorem ideleInfiniteCoord_ideleOfUnits (zi : ∀ w : InfinitePlace K, w.Completion'ˣ)
    (z : ∀ v : HeightOneSpectrum R, (v.adicCompletion K)ˣ)
    (hz : ∀ᶠ v in Filter.cofinite, z v ∈ (v.adicCompletionIntegers K).units)
    (w : InfinitePlace K) : w.ideleInfiniteCoord (ideleOfUnits zi z hz) = zi w := by
  apply Units.ext
  rw [InfinitePlace.coe_ideleInfiniteCoord]
  rfl

end TauCeti.GlobalNumberFields

end Coordinates

/-! ### The idele group as a restricted product of local unit groups -/

namespace NumberField.IdeleGroup'

open scoped RestrictedProduct

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

variable {R K}

end NumberField.IdeleGroup'

section CoordinateContinuity

open NumberField.IdeleGroup'

variable {K : Type*} [Field K]
variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]

end CoordinateContinuity

namespace NumberField.IdeleGroup'

open Filter Topology

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

end NumberField.IdeleGroup'

namespace TauCeti.GlobalNumberFields

open scoped NumberField.AdeleRing'

variable (K : Type*) [Field K] [NumberField K]

variable {K}

/-! ### Multiplication by the infinite component of an idele -/

local notation "eMixed" => InfiniteAdeleRing'.continuousAddEquivMixedSpace K

end TauCeti.GlobalNumberFields
