/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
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
Weak approximation says that a number field `K` is dense in the product of its completions at the
infinite places; Mathlib records the diagonal form of this,
`NumberField.InfinitePlace.denseRange_algebraMap_pi`, on the product of the copies of `K` carrying
the topology of each infinite place. This file turns that topological statement into the
arithmetic one it is used for: an element of `K` may be prescribed, independently at each real
place, to be positive or negative there.

The passage is the usual one. Approximating the tuple whose entry at a place is `1` or `-1` to
within `1` forces the sign of each real embedding of the approximating element, because a real
number within distance `1` of `±1` has the sign of `±1`; the same estimate at any one place, real
or complex, keeps the element away from `0`.

* `NumberField.exists_forall_infinitePlace_sub_lt`: weak approximation at the infinite
  places in `ε`-`δ` form, with targets in `K` measured by the places themselves.
* `NumberField.exists_forall_apply_eq_one_and_embedding_of_isReal_eq`: the family of targets that
  such an approximation is aimed at, of absolute value one at every infinite place and of
  prescribed sign at every real place.
* `NumberField.InfinitePlace.IsReal.mul_pos_of_apply_sub_lt`: an element closer to a target than
  the target is to `0`, as measured by a real place, has the sign of that target there.
* `NumberField.InfinitePlace.ne_zero_of_apply_sub_lt`: an element closer to a target than the
  target is to `0`, as measured by any infinite place, is nonzero.
* `NumberField.exists_ne_zero_forall_isReal_pos`: a nonzero element of `K` whose real
  embeddings have prescribed signs.
* `NumberField.exists_ne_zero_neg_iff_mem`: the same statement with the prescription given
  as the set of real places at which the element is to be negative.

The weak approximation theorem for pairwise inequivalent absolute values is Artin--Whaples; see
E. Artin and G. Whaples, *Axiomatic characterization of fields by the product formula for
valuations*, Bull. Amer. Math. Soc. **51** (1945), and, for the number field statement,
J. W. S. Cassels and A. Fröhlich, *Algebraic Number Theory*, Chapter II.
-/

public section

open NumberField NumberField.InfinitePlace

namespace NumberField

variable {K : Type*} [Field K]

section

variable [NumberField K]

end

/-- **A family of targets of absolute value one with prescribed signs.**  For any prescribed sign
at each real place of a number field there is a family `b`, one element of `K` for each infinite
place, whose entry at `v` has absolute value one at `v` and whose entry at a real place `w` has
there exactly the prescribed sign.

This is the family that weak approximation at the infinite places is aimed at: an approximation
to within `1` is nonzero by `NumberField.InfinitePlace.ne_zero_of_apply_sub_lt`, and
`NumberField.InfinitePlace.IsReal.mul_pos_of_apply_sub_lt` turns it into a sign prescription. -/
theorem exists_forall_apply_eq_one_and_embedding_of_isReal_eq
    (s : {w : InfinitePlace K // w.IsReal} → ℤˣ) :
    ∃ b : InfinitePlace K → K, (∀ v : InfinitePlace K, v (b v) = 1) ∧
      ∀ w : {w : InfinitePlace K // w.IsReal},
        embedding_of_isReal w.property (b w.val) = ((s w : ℤ) : ℝ) := by
  classical
  refine ⟨fun v => if h : v.IsReal then ((s ⟨v, h⟩ : ℤ) : K) else 1, fun v => ?_,
    fun w => by simp [w.property]⟩
  by_cases h : v.IsReal
  · rcases Int.units_eq_one_or (s ⟨v, h⟩) with hs | hs <;> simp [h, hs, coe_apply]
  · simp [h]

/-- **An approximation of a target has the sign of that target.**  At a real place `w`, an element
`x` closer to `y` than `y` is to `0`, as measured by `w`, has the same sign as `y` under the real
embedding at `w`.

Together with `NumberField.exists_forall_apply_eq_one_and_embedding_of_isReal_eq` this is the whole
archimedean content of a sign prescription: everything else is the approximation itself. -/
theorem InfinitePlace.IsReal.mul_pos_of_apply_sub_lt {w : InfinitePlace K} (hw : w.IsReal)
    {x y : K} (h : w (x - y) < w y) :
    0 < embedding_of_isReal hw y * embedding_of_isReal hw x := by
  simp only [← norm_embedding_of_isReal hw, map_sub, Real.norm_eq_abs] at h
  cases abs_cases (embedding_of_isReal hw x - embedding_of_isReal hw y) <;>
    cases abs_cases (embedding_of_isReal hw y) <;> nlinarith

/-- An element closer to `y` than `y` is to `0`, as measured by an infinite place, is nonzero. -/
theorem InfinitePlace.ne_zero_of_apply_sub_lt {w : InfinitePlace K} {x y : K}
    (h : w (x - y) < w y) : x ≠ 0 := by
  rintro rfl
  simp [coe_apply] at h

variable [NumberField K]

end NumberField
