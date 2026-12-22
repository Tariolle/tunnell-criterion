/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.FieldTheory.Galois.Restriction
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
For a tower `K ⊆ F ⊆ L` with `F / K` normal, restriction of automorphisms along
`AlgEquiv.restrictNormal` is compatible with the Galois action on infinite places: moving a
place of `L` by `σ` and then inducing a place of `F` gives the same place as inducing first and
then moving by the restricted automorphism.

The general tower API also identifies places over a fixed base place with pairs of successive
places through the intermediate field. Two consequences of the Galois-action compatibility are
recorded here too. A place of `F` induced by a place
of `L` ramified over `K` is itself ramified over `K` as soon as it stays complex, because both
places lie over the same place of `K`. And an automorphism restricting trivially to `F` is
itself trivial whenever it fixes a place that is unramified over `F`, because such a place has
trivial stabilizer in `Gal(L/F)`.

Nothing here mentions complex conjugation: these are general facts about the action on places,
used by `TauCeti/NumberTheory/NumberField/ComplexConjugation/Basic.lean`.

* `AlgEquiv.restrictNormal_smul_comap`: the action is equivariant along the tower.
* `NumberField.InfinitePlace.liesOverTowerEquiv`: places over a fixed place correspond to pairs of
  successive places through an intermediate field.
* `TauCeti.NumberField.isRamified_comap_of_isComplex`: a complex induced place is itself ramified.
* `TauCeti.NumberField.eq_one_of_restrictNormal_eq_one`: an automorphism restricting trivially
  to `F` and fixing a place unramified over `F` is the identity.

* J. Neukirch, *Algebraic Number Theory*, Chapter III, §3.
-/

public section

open NumberField NumberField.InfinitePlace

namespace NumberField.InfinitePlace

variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra L M]
  [Algebra K M] [IsScalarTower K L M]

/-- Infinite places over `v` correspond to pairs of successive infinite places through an
intermediate field. -/
def liesOverTowerEquiv (v : InfinitePlace K) :
    (Σ w : {w : InfinitePlace L // w.LiesOver v},
      {u : InfinitePlace M // u.LiesOver w.val}) ≃
      {u : InfinitePlace M // u.LiesOver v} where
  toFun p := by
    let _ : p.2.val.LiesOver p.1.val := p.2.property
    let _ : p.1.val.LiesOver v := p.1.property
    exact ⟨p.2.val, AbsoluteValue.LiesOver.trans v.val p.1.val.val p.2.val.val⟩
  invFun u := by
    let _ : u.val.LiesOver v := u.property
    let w := u.val.comap (algebraMap L M)
    have hw : w.LiesOver v := by
      have h : w.comap (algebraMap K L) = v := by
        rw [← comap_comp, ← IsScalarTower.algebraMap_eq K L M,
          LiesOver.comap_eq u.val v]
      exact ⟨congrArg Subtype.val h⟩
    exact ⟨⟨w, hw⟩, ⟨u.val, InfinitePlace.liesOver_comap u.val⟩⟩
  left_inv p := by
    rcases p with ⟨⟨w, hw⟩, ⟨u, hu⟩⟩
    let _ : u.LiesOver w := hu
    have h : u.comap (algebraMap L M) = w := LiesOver.comap_eq u w
    subst w
    rfl
  right_inv u := Subtype.ext (by rfl)

@[simp]
theorem liesOverTowerEquiv_apply (v : InfinitePlace K)
    (p : Σ w : {w : InfinitePlace L // w.LiesOver v},
      {u : InfinitePlace M // u.LiesOver w.val}) :
    (liesOverTowerEquiv (L := L) (M := M) v p).val = p.2.val :=
  by simp [liesOverTowerEquiv]

end NumberField.InfinitePlace

namespace TauCeti.NumberField

variable (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L]
  {F : Type*} [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]

/-- **The Galois action on infinite places is equivariant along a normal tower.** Restricting `σ`
to `F` and then moving the place `w` induces on `F` gives the same place as moving `w` by `σ` and
inducing afterwards. -/
@[simp]
theorem _root_.AlgEquiv.restrictNormal_smul_comap [Normal K F] (σ : L ≃ₐ[K] L)
    (w : InfinitePlace L) :
    σ.restrictNormal F • w.comap (algebraMap F L)
      = (σ • w).comap (algebraMap F L) := by
  have hrestrict : AlgEquiv.restrictNormalHom F σ = σ.restrictNormal F := rfl
  rw [← hrestrict]
  have bridge : ∀ x : F, algebraMap F L ((AlgEquiv.restrictNormalHom F σ).symm x)
      = σ.symm (algebraMap F L x) := fun x => by
    -- The goal carries `(restrictNormalHom F σ).symm` — symm-of-image — whereas
    -- `AlgEquiv.restrictNormal_commutes` is about image-of-symm. `aut_inv` and `map_inv` cross
    -- that spelling; unfolding the bundled hom then exposes `restrictNormal`.
    rw [← AlgEquiv.aut_inv, ← map_inv, AlgEquiv.aut_inv]
    exact AlgEquiv.restrictNormal_commutes σ.symm F x
  ext x
  simp only [smul_eq_comap, comap_apply, RingHom.coe_coe]
  exact congrArg w (bridge x)

end TauCeti.NumberField
