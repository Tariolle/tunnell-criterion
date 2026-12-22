/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.Normed.Field.WithAbs
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
A ring isomorphism `e : K ≃+* L` of fields pushes infinite places forward by pulling back along
`e.symm`, giving a bijection `NumberField.InfinitePlace.equivOfRingEquiv e` between
`InfinitePlace K` and `InfinitePlace L`. Because `e` is an isomorphism, this bijection preserves
real and complex places, multiplicities, and the canonical real embeddings at real places, and
restricts to a bijection `NumberField.InfinitePlace.realEquivOfRingEquiv e` between the subtypes of
real places. When a commuting square of field isomorphisms relates two extensions, the induced
bijections preserve unramifiedness at infinite places.

Both constructions are functorial in `e` and require no number-field hypothesis on `K` or `L`. In
particular, they identify the infinite and real places of a field with those of any isomorphic copy
in another universe, such as `Shrink K`.

* `NumberField.InfinitePlace.equivOfRingEquiv`: the bijection `InfinitePlace K ≃ InfinitePlace L`
  induced by `e : K ≃+* L`.
* `NumberField.InfinitePlace.realEquivOfRingEquiv`: the induced bijection
  `{w : InfinitePlace K // w.IsReal} ≃ {w : InfinitePlace L // w.IsReal}` on real places.

* `NumberField.InfinitePlace.equivOfRingEquiv_apply`,
  `NumberField.InfinitePlace.equivOfRingEquiv_mk`: evaluation of the transported place and
  compatibility with `InfinitePlace.mk`.
* `NumberField.InfinitePlace.equivOfRingEquiv_refl_apply`,
  `NumberField.InfinitePlace.equivOfRingEquiv_refl`,
  `NumberField.InfinitePlace.equivOfRingEquiv_symm`,
  `NumberField.InfinitePlace.equivOfRingEquiv_trans_apply`,
  `NumberField.InfinitePlace.equivOfRingEquiv_trans`: functoriality on elements and as bundled
  bijections.
* `NumberField.InfinitePlace.isReal_equivOfRingEquiv_iff`,
  `NumberField.InfinitePlace.isComplex_equivOfRingEquiv_iff`,
  `NumberField.InfinitePlace.mult_equivOfRingEquiv`: preservation of realness, complexity, and
  multiplicity.
* `NumberField.InfinitePlace.embedding_of_isReal_equivOfRingEquiv`: the real embedding of the
  transported place is the real embedding of the original place composed with `e.symm`.
* `NumberField.InfinitePlace.realEquivOfRingEquiv_refl_apply`,
  `NumberField.InfinitePlace.realEquivOfRingEquiv_refl`,
  `NumberField.InfinitePlace.realEquivOfRingEquiv_symm`,
  `NumberField.InfinitePlace.realEquivOfRingEquiv_trans_apply`,
  `NumberField.InfinitePlace.realEquivOfRingEquiv_trans`: functoriality of `realEquivOfRingEquiv`.
* `NumberField.InfinitePlace.eq_equivOfRingEquiv_iff`: an infinite place `w'` equals
  `equivOfRingEquiv e w` iff `∀ x, w' (e x) = w x`.
* `NumberField.InfinitePlace.isUnramified_equivOfRingEquiv_iff`,
  `IsUnramifiedAtInfinitePlaces.of_equiv_equiv`, `IsUnramifiedAtInfinitePlaces.iff_of_equiv_equiv`:
  transport of unramifiedness at infinite places across compatible field isomorphisms.
-/

public section

namespace NumberField.InfinitePlace

variable {K L M : Type*} [Field K] [Field L] [Field M]

/-- The bijection between the infinite places of two fields induced by a ring isomorphism
`e : K ≃+* L`, sending `w` to `w.comap e.symm`. -/
def equivOfRingEquiv (e : K ≃+* L) : InfinitePlace K ≃ InfinitePlace L where
  toFun w := w.comap (e.symm : L →+* K)
  invFun w := w.comap (e : K →+* L)
  left_inv w := by
    dsimp only
    rw [← comap_comp]
    convert w.comap_id
    ext x
    exact e.symm_apply_apply x
  right_inv w := by
    dsimp only
    rw [← comap_comp]
    convert w.comap_id
    ext x
    exact e.apply_symm_apply x

-- Not `@[simp]`: unfolding `equivOfRingEquiv` to `comap` would take the `equivOfRingEquiv_*`
-- lemmas out of simp normal form.
/-- `equivOfRingEquiv e` sends an infinite place `w` to `w.comap e.symm`. -/
theorem equivOfRingEquiv_eq_comap (e : K ≃+* L) (w : InfinitePlace K) :
    equivOfRingEquiv e w = w.comap (e.symm : L →+* K) :=
  (rfl)

/-- Evaluating `equivOfRingEquiv e w` at `x : L` evaluates `w` at `e.symm x`. -/
@[simp]
theorem equivOfRingEquiv_apply (e : K ≃+* L) (w : InfinitePlace K) (x : L) :
    equivOfRingEquiv e w x = w (e.symm x) := by
  rw [equivOfRingEquiv_eq_comap, comap_apply, RingHom.coe_coe]

-- Not `@[simp]`: `equivOfRingEquiv_refl_apply` is the simp form.

-- Not `@[simp]`: `equivOfRingEquiv_trans_apply` is the simp form, rewriting in the opposite
-- direction.

-- Not `@[simp]`: `realEquivOfRingEquiv_refl_apply` is the simp form.

-- Not `@[simp]`: `realEquivOfRingEquiv_trans_apply` is the simp form, rewriting in the opposite
-- direction.

/-- An infinite place `w'` of `L` equals `equivOfRingEquiv e w` precisely when `e` intertwines `w`
and `w'` on every element of `K`. -/
theorem eq_equivOfRingEquiv_iff {e : K ≃+* L} {w : InfinitePlace K} {w' : InfinitePlace L} :
    w' = equivOfRingEquiv e w ↔ ∀ x, w' (e x) = w x := by
  refine ⟨fun h x ↦ by subst h; simp, fun h ↦ InfinitePlace.ext _ _ fun y ↦ ?_⟩
  rw [equivOfRingEquiv_apply, ← h, e.apply_symm_apply]

end NumberField.InfinitePlace
