/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Extension
public import TauCeti.RingTheory.Norm.Units
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Complex
import Backport.Mathlib.FieldTheory.IsRealClosed.Real
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
Let `L / K` be an extension of fields and let `w` be an infinite place of `L` lying over the
infinite place `v` of `K`. Through the extension embeddings `K_v → ℂ` and `L_w → ℂ`, the norm
`N_{L_w/K_v}` of the completed extension is one of three explicit maps.

* If `w` is unramified over `v`, then `L_w = K_v` and the norm is the inverse of the completion
  map. Read in `ℂ`, it is the identity when `w.embedding` extends `v.embedding`, and complex
  conjugation when the conjugate of `w.embedding` extends it.
* If `w` is ramified over `v`, so that `w` is complex and `v` is real, then the norm is
  `z ↦ |z|²`, and the norm group `N_{L_w/K_v}(L_wˣ)` consists of the positive elements.

At a complex place every unit is moreover an `n`-th power for every `n ≠ 0`.

These formulas compute the archimedean components of the norm map of ideles. The norm preserves
the normalized absolute value: at a complex place over a real place the source uses the square
of the ordinary absolute value, exactly as the norm does.

* `NumberField.InfinitePlace.completionNormalizedAbsValue_norm`: the norm preserves normalized
  absolute values at infinite places.
* `NumberField.InfinitePlace.Completion'.extensionEmbedding_norm_of_isUnramified`: at an
  unramified place, the norm is the identity in `ℂ`.
* `NumberField.InfinitePlace.Completion'.extensionEmbedding_norm_of_isUnramified_conjugate`: the
  same, when the conjugate of `w.embedding` extends `v.embedding`; the norm is then complex
  conjugation.
* `NumberField.InfinitePlace.Completion'.extensionEmbeddingOfIsReal_norm_of_isReal`: at a real
  place over a real place, the norm is the identity of `ℝ`.
* `NumberField.InfinitePlace.Completion'.extensionEmbeddingOfIsReal_norm_of_isRamified`: at a
  complex place over a real place, the norm is `Complex.normSq`.
* `NumberField.InfinitePlace.Completion'.mem_normGroup_iff_of_isRamified`: at a complex place over
  a real place, the norms are the positive elements.
* `NumberField.InfinitePlace.Completion'.mem_range_powMonoidHom`: a unit of an archimedean
  completion that is positive at a real place is an `n`-th power.

* J. Neukirch, *Algebraic Number Theory*, Chapter II, §8.
-/

public section

open NumberField NumberField.ComplexEmbedding ComplexConjugate
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace NumberField.InfinitePlace.Completion'

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {v : InfinitePlace K}
  {w : InfinitePlace L} [w.LiesOver v]

end NumberField.InfinitePlace.Completion'

namespace NumberField.InfinitePlace

open Completion'

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

end NumberField.InfinitePlace

/-! ### `n`-th powers at an infinite place -/

namespace NumberField.InfinitePlace.Completion'

variable {K : Type*} [Field K] {w : InfinitePlace K}

/-- **Units of an archimedean completion that are positive at a real place are `n`-th powers.**
At a real place this is the existence of real `n`-th roots of positive numbers; at a complex place
every unit is an `n`-th power. -/
theorem mem_range_powMonoidHom {n : ℕ} (hn : n ≠ 0) (y : w.Completion'ˣ)
    (hy : ∀ hw : w.IsReal, 0 < extensionEmbeddingOfIsReal hw y) :
    y ∈ (powMonoidHom n : w.Completion'ˣ →* w.Completion'ˣ).range := by
  by_cases hw : w.IsReal
  · let e := ringEquivRealOfIsReal hw
    have hpos : 0 < e y := by simpa [e] using hy hw
    obtain ⟨r, hr⟩ := IsRealClosed.exists_eq_pow_of_nonneg hpos.le hn
    have ht0 : e.symm r ≠ 0 :=
      (map_ne_zero e.symm).2 fun h ↦ hpos.ne' (by rw [hr, h, zero_pow hn])
    refine ⟨Units.mk0 _ ht0, Units.ext ?_⟩
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, ← hr,
      RingEquiv.symm_apply_apply]
  · let e := ringEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp hw)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (e y) (Nat.pos_of_ne_zero hn)
    have hz0 : e.symm z ≠ 0 := by
      refine (map_ne_zero e.symm).2 fun h ↦ ?_
      rw [h, zero_pow hn] at hz
      exact (map_ne_zero e).2 y.ne_zero hz.symm
    refine ⟨Units.mk0 _ hz0, Units.ext ?_⟩
    rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hz,
      RingEquiv.symm_apply_apply]

end NumberField.InfinitePlace.Completion'
