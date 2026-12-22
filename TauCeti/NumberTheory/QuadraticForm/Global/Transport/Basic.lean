/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Backport.Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import TauCeti.NumberTheory.HilbertSymbol.Basic
public import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Transport
public import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.NeZero
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Fin.SuccPredOrder
public import Mathlib.Order.SuccPred.IntervalSucc
public import TauCeti.LinearAlgebra.QuadraticForm.Binary
public import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.BaseChange
public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import TauCeti.LinearAlgebra.QuadraticForm.Representation
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
public import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
public import TauCeti.NumberTheory.HilbertSymbol.NormSubgroup
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.QuadraticForm.Global.Discriminant
public import TauCeti.NumberTheory.QuadraticForm.Global.Operations
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
import TauCeti.Algebra.Ring.Hom
import TauCeti.Analysis.Normed.Field.WithAbs
public import Backport.Patch.Mathlib.Algebra.Quaternion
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
A ring isomorphism `e : K ≃+* L` of number fields identifies the finite places of `K` with those of
`L` by `HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)` and the infinite and
real places of `K` with those of `L` by `NumberField.InfinitePlace.equivOfRingEquiv e` and
`NumberField.InfinitePlace.realEquivOfRingEquiv e`. At each pair of corresponding finite places `v`
and `w`, `adicCompletionCongr` extends `e` to a ring isomorphism `K_v ≃+* L_w` that intertwines
`unitAtFinitePlace`, preserves local squares, preserves the norm-equation Hilbert symbol and the
local and finite Hasse invariants, and preserves solvability of the quadratic norm equation
`a = x² - d y²`. At each pair of corresponding infinite places `w` and `w'`,
`AbsoluteValue.Completion.congr` extends `e` to `K_w ≃+* L_{w'}` and likewise preserves
solvability of `a = x² - d y²`; at real places `realEquivOfRingEquiv e` intertwines
`unitAtRealPlace` on the nose in `ℝˣ`.

Reindexing along the place bijections shows that the product of the finite-place Hilbert symbols
`(a_v, b_v)_v`, the product of the real-place Hilbert symbols `(a_w, b_w)_w`, and everywhere-local
solvability of `a = x² - d y²` are all invariant under `e`. In particular, global statements
expressed through local squareness, localized Hilbert symbols, regular-form classes, finite Hasse
signs, or local norm equations transfer along `Shrink.ringEquiv K : Shrink.{0} K ≃+* K` from `Type`
to number fields in any universe.

* `TauCeti.units_map_adicCompletionCongr_unitAtFinitePlace`: `adicCompletionCongr` intertwines
  `unitAtFinitePlace` with `Units.map e`.
* `TauCeti.isSquare_unitAtFinitePlace_iff_of_ringEquiv`,
  `TauCeti.isSquare_unitAtFinitePlace_equivOfRingEquiv`: local squareness at a finite place is
  preserved along `e`.
* `TauCeti.hilbertSymbol_unitAtFinitePlace_of_ringEquiv`,
  `TauCeti.hilbertSymbol_unitAtFinitePlace_equivOfRingEquiv`: the localized Hilbert symbol at a
  finite place is preserved along `e`.
* `TauCeti.finprod_hilbertSymbol_unitAtFinitePlace_ringEquiv`: the product of the finite-place
  Hilbert symbols is preserved along `e`.
* `TauCeti.RegularFormClass.localHasse_baseChange_adicCompletion_mapRingEquiv`: transporting a
  global regular-form class along a field isomorphism of number fields preserves its local Hasse
  invariant at corresponding finite places.
* `QuadraticForm.finiteHasse_eq_of_semilinearEquiv_of_valuation_eq`,
  `QuadraticForm.finiteHasse_eq_of_semilinearEquiv`,
  `QuadraticForm.finiteHasse_equivOfRingEquiv_of_semilinearEquiv`,
  `QuadraticForm.finiteHasse_transport_equivOfRingEquiv`: regular quadratic forms intertwined by
  a semilinear equivalence over an isomorphism of number fields have the same finite Hasse sign at
  corresponding finite places.
* `RingEquiv.exists_sq_sub_mul_sq_adicCompletion_iff_of_ringEquiv`,
  `RingEquiv.exists_sq_sub_mul_sq_adicCompletion_equivOfRingEquiv`,
  `RingEquiv.forall_adicCompletion_exists_sq_sub_mul_sq_iff_of_ringEquiv`: solvability of
  `a = x² - d y²` in adic completions is preserved along `e`.
* `TauCeti.unitAtRealPlace_realEquivOfRingEquiv`,
  `TauCeti.unitAtRealPlace_realEquivOfRingEquiv_units_map`: `unitAtRealPlace` at a transported real
  place pulls back along `e.symm`, and is unchanged when both place and unit are transported along
  `e`.
* `TauCeti.prod_hilbertSymbol_unitAtRealPlace_ringEquiv`: the product of the real-place Hilbert
  symbols is preserved along `e`.
* `TauCeti.exists_sq_sub_mul_sq_infinitePlaceCompletion_iff_of_apply_eq`,
  `RingEquiv.exists_sq_sub_mul_sq_infinitePlaceCompletion_equivOfRingEquiv`,
  `RingEquiv.forall_infinitePlaceCompletion_exists_sq_sub_mul_sq_iff_of_ringEquiv`: solvability of
  `a = x² - d y²` in archimedean completions is preserved along `e`.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace

section FinitePlace

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace TauCeti

/-- Extending a valuation-preserving isomorphism `e : K ≃+* L` to the adic completions intertwines
`unitAtFinitePlace` with `Units.map e`. -/
@[simp]
theorem units_map_adicCompletionCongr_unitAtFinitePlace
    {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)} {e : K ≃+* L}
    (he : ∀ x, w.valuation L (e x) = v.valuation K x) (a : Kˣ) :
    Units.map (adicCompletionCongr v w e he : v.adicCompletion K →* w.adicCompletion L)
        (v.unitAtFinitePlace a) =
      w.unitAtFinitePlace (Units.map (e : K →* L) a) := by
  ext
  simp

/-- Local squareness at a finite place is preserved under a ring isomorphism `e : K ≃+* L` of
number fields carrying `v` to `w`. -/
theorem isSquare_unitAtFinitePlace_iff_of_ringEquiv (e : K ≃+* L)
    {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    (hvw : w.asIdeal = Ideal.map (RingOfIntegers.mapRingEquiv e) v.asIdeal) (a : Kˣ) :
    IsSquare (w.unitAtFinitePlace (Units.map (e : K →* L) a)) ↔
      IsSquare (v.unitAtFinitePlace a) := by
  have he := e.valuation_apply_of_asIdeal_eq hvw
  let f := Units.mapEquiv (adicCompletionCongr v w e he).toMulEquiv
  have hf : f (v.unitAtFinitePlace a) = w.unitAtFinitePlace (Units.map (e : K →* L) a) :=
    units_map_adicCompletionCongr_unitAtFinitePlace he a
  rw [← hf]
  exact ⟨fun h ↦ by simpa using h.map f.symm, fun h ↦ h.map f⟩

/-- Local squareness at a finite place is preserved when both the place and the unit are
transported along `e : K ≃+* L`. -/
@[simp]
theorem isSquare_unitAtFinitePlace_equivOfRingEquiv (e : K ≃+* L)
    (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    IsSquare
        ((HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).unitAtFinitePlace
          (Units.map (e : K →* L) a)) ↔
      IsSquare (v.unitAtFinitePlace a) :=
  isSquare_unitAtFinitePlace_iff_of_ringEquiv e
    (asIdeal_equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v) a

end TauCeti

namespace QuadraticForm

open TauCeti

section SemilinearEquiv

variable {σ : K →+* L} {σ' : L →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {W : Type*} [AddCommGroup W] [Module L W] [FiniteDimensional L W]

end SemilinearEquiv

end QuadraticForm

namespace RingEquiv

/-- Solvability of `a = x² - d y²` in the adic completion is preserved under a ring isomorphism
`e : K ≃+* L` of number fields carrying `v` to `w`. -/
theorem exists_sq_sub_mul_sq_adicCompletion_iff_of_ringEquiv (e : K ≃+* L)
    {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    (hvw : w.asIdeal = Ideal.map (RingOfIntegers.mapRingEquiv e) v.asIdeal) (d a : K) :
    (∃ x y : w.adicCompletion L,
        algebraMap L (w.adicCompletion L) (e a) =
          x ^ 2 - algebraMap L (w.adicCompletion L) (e d) * y ^ 2) ↔
      ∃ x y : v.adicCompletion K,
        algebraMap K (v.adicCompletion K) a =
          x ^ 2 - algebraMap K (v.adicCompletion K) d * y ^ 2 := by
  have he := e.valuation_apply_of_asIdeal_eq hvw
  rw [← adicCompletionCongr_algebraMap he a, ← adicCompletionCongr_algebraMap he d,
    (adicCompletionCongr v w e he).exists_eq_sq_sub_mul_sq_map_iff]

/-- Solvability of `a = x² - d y²` in the adic completion is preserved when both the finite place
and the coefficients are transported along `e : K ≃+* L`. -/
theorem exists_sq_sub_mul_sq_adicCompletion_equivOfRingEquiv (e : K ≃+* L)
    (v : HeightOneSpectrum (𝓞 K)) (d a : K) :
    (∃ x y :
        (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).adicCompletion L,
        algebraMap L
          ((HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).adicCompletion L)
          (e a) =
          x ^ 2 -
            algebraMap L
              ((HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v).adicCompletion
                L) (e d) * y ^ 2) ↔
      ∃ x y : v.adicCompletion K,
        algebraMap K (v.adicCompletion K) a =
          x ^ 2 - algebraMap K (v.adicCompletion K) d * y ^ 2 :=
  e.exists_sq_sub_mul_sq_adicCompletion_iff_of_ringEquiv
    (asIdeal_equivOfRingEquiv (RingOfIntegers.mapRingEquiv e) v) d a

/-- Solvability of `a = x² - d y²` in every finite completion is preserved under a ring isomorphism
`e : K ≃+* L` of number fields. -/
theorem forall_adicCompletion_exists_sq_sub_mul_sq_iff_of_ringEquiv (e : K ≃+* L) (d a : K) :
    (∀ w : HeightOneSpectrum (𝓞 L), ∃ x y : w.adicCompletion L,
        algebraMap L (w.adicCompletion L) (e a) =
          x ^ 2 - algebraMap L (w.adicCompletion L) (e d) * y ^ 2) ↔
      ∀ v : HeightOneSpectrum (𝓞 K), ∃ x y : v.adicCompletion K,
        algebraMap K (v.adicCompletion K) a =
          x ^ 2 - algebraMap K (v.adicCompletion K) d * y ^ 2 :=
  ((HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)).forall_congr fun v ↦
    (e.exists_sq_sub_mul_sq_adicCompletion_equivOfRingEquiv v d a).symm).symm

end RingEquiv

end FinitePlace

section InfinitePlace

variable {K L : Type*} [Field K] [Field L]

namespace TauCeti

-- Not `@[simp]`: `unitAtRealPlace_realEquivOfRingEquiv` already simplifies the left-hand side.

/-- Solvability of `a = x² - d y²` in an archimedean completion is preserved under a ring
isomorphism `e : K ≃+* L` intertwining `w` and `w'`. -/
theorem exists_sq_sub_mul_sq_infinitePlaceCompletion_iff_of_apply_eq
    {e : K ≃+* L} {w : InfinitePlace K} {w' : InfinitePlace L}
    (hw : ∀ x, w' (e x) = w x) (d a : K) :
    (∃ x y : w'.Completion',
        algebraMap L w'.Completion' (e a) =
          x ^ 2 - algebraMap L w'.Completion' (e d) * y ^ 2) ↔
      ∃ x y : w.Completion',
        algebraMap K w.Completion' a =
          x ^ 2 - algebraMap K w.Completion' d * y ^ 2 := by
  rw [← AbsoluteValue.Completion.congr_algebraMap hw a,
    ← AbsoluteValue.Completion.congr_algebraMap hw d,
    (AbsoluteValue.Completion.congr e hw).exists_eq_sq_sub_mul_sq_map_iff]

end TauCeti

namespace RingEquiv

/-- Solvability of `a = x² - d y²` in an archimedean completion is preserved when both the infinite
place and the coefficients are transported along `e : K ≃+* L`. -/
theorem exists_sq_sub_mul_sq_infinitePlaceCompletion_equivOfRingEquiv (e : K ≃+* L)
    (w : InfinitePlace K) (d a : K) :
    (∃ x y : (InfinitePlace.equivOfRingEquiv e w).Completion',
        algebraMap L (InfinitePlace.equivOfRingEquiv e w).Completion' (e a) =
          x ^ 2 - algebraMap L (InfinitePlace.equivOfRingEquiv e w).Completion' (e d) * y ^ 2) ↔
      ∃ x y : w.Completion',
        algebraMap K w.Completion' a =
          x ^ 2 - algebraMap K w.Completion' d * y ^ 2 :=
  TauCeti.exists_sq_sub_mul_sq_infinitePlaceCompletion_iff_of_apply_eq
    (InfinitePlace.eq_equivOfRingEquiv_iff.mp rfl) d a

/-- Solvability of `a = x² - d y²` in every archimedean completion is preserved under a ring
isomorphism `e : K ≃+* L` of fields. -/
theorem forall_infinitePlaceCompletion_exists_sq_sub_mul_sq_iff_of_ringEquiv (e : K ≃+* L)
    (d a : K) :
    (∀ w' : InfinitePlace L, ∃ x y : w'.Completion',
        algebraMap L w'.Completion' (e a) =
          x ^ 2 - algebraMap L w'.Completion' (e d) * y ^ 2) ↔
      ∀ w : InfinitePlace K, ∃ x y : w.Completion',
        algebraMap K w.Completion' a =
          x ^ 2 - algebraMap K w.Completion' d * y ^ 2 :=
  ((InfinitePlace.equivOfRingEquiv e).forall_congr fun w ↦
    (e.exists_sq_sub_mul_sq_infinitePlaceCompletion_equivOfRingEquiv w d a).symm).symm

end RingEquiv

end InfinitePlace
