/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Backport.Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import TauCeti.Analysis.Normed.Ring.WithAbs
import TauCeti.Analysis.Complex.Basic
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
`NumberField.InfinitePlace.completionNormalizedAbsValue` is the norm on `w.Completion'` raised to
`w.mult`, as a multiplicative map with zero. The exponent is one at real places and two at complex
places. For a number field, its restriction agrees with the normalization in
`NumberField.prod_abs_eq_one`; these completion-side maps supply the archimedean factors of the
idele norm.

`NumberField.InfinitePlace.Completion'.norm_extensionEmbedding` and
`NumberField.InfinitePlace.Completion'.abs_extensionEmbeddingOfIsReal` say that the embeddings of
the completion into `ℂ` and, at a real place, into `ℝ` preserve norms.
`NumberField.InfinitePlace.Completion'.norm_algebraMap` compares the completion norm with the place
absolute value on the dense base field (so natural numbers and numerals keep their usual
absolute value, `NumberField.InfinitePlace.Completion'.norm_natCast`), and
`NumberField.InfinitePlace.Completion'.extensionEmbeddingOfIsReal_algebraMap` the real embedding of
the completion at a real place with the real embedding of the place. Moreover
`NumberField.InfinitePlace.Completion'.funext_of_continuous` says that continuous maps out of the
completion are determined by their values on it. The normalized value is continuous.

Archimedean completions are nontrivially normed fields of characteristic zero, second countable
since they are isometric to `ℝ` or `ℂ`, and the diagonal embeddings form scalar towers over any
commutative semiring base.

Since there is no ring homomorphism `ℂ →+* ℝ`, the completion at a real place is not isomorphic
to `ℂ` (`NumberField.InfinitePlace.IsReal.not_nonempty_ringEquiv_complex`).

* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Chapter II.
-/

public section
noncomputable section

namespace NumberField.InfinitePlace

open NumberField
open scoped WithZero

variable {K : Type*} [Field K]

/-- An archimedean completion is a nontrivially normed field. -/
instance Completion'.instNontriviallyNormedField (v : InfinitePlace K) :
    NontriviallyNormedField v.Completion' where
  non_trivial := by
    refine ⟨2, ?_⟩
    rw [← (Completion'.isometry_extensionEmbedding v).norm_map_of_map_zero
      (map_zero _), map_ofNat]
    norm_num

/-- An archimedean completion has characteristic zero. -/
instance Completion'.instCharZero (w : InfinitePlace K) : CharZero w.Completion' :=
  (Completion'.extensionEmbedding w).charZero

/-- The algebra map of `K` into its completion at an infinite place is the coercion. -/
theorem Completion'.algebraMap_apply_eq_coe (w : InfinitePlace K) (x : K) :
    algebraMap K w.Completion' x = (x : w.Completion') := by
  rfl

/-- The diagonal algebra structures on an archimedean completion form a scalar tower. -/
instance {R : Type*} [CommSemiring R] [Algebra R K] (w : InfinitePlace K) :
    IsScalarTower R K w.Completion' :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

end NumberField.InfinitePlace
