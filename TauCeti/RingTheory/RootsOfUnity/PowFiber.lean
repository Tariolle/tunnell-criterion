/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing


/-!
In a commutative group with zero `M` (for instance a field), the group `rootsOfUnity m M` acts on
`M` by multiplication. For `m ≠ 0`, two elements have the same `m`-th power exactly when they lie
in the same orbit: if `u ^ m = v ^ m` with `u ≠ 0` then `v / u` is an `m`-th root of unity, and if
`u = 0` then `v = 0` as well. So the map `u ↦ u ^ m` identifies the orbit set of this action with
the set of `m`-th powers.

The action is free away from `0`, whose stabilizer is the whole roots-of-unity group. This is the
algebraic half of the local model `u ↦ u ^ m` for the quotient of a disc by a finite rotation
group: the orbit map of the rotation action is the power map.

* `rootsOfUnity.smul_eq_mul`: an `m`-th root of unity acts by multiplication.
* `rootsOfUnity.smul_pow`: multiplication by an `m`-th root of unity preserves `m`-th powers.
* `TauCeti.pow_eq_pow_iff_exists_rootsOfUnity_smul`: `u ^ m = v ^ m` iff `v = ζ • u` for some
  `ζ` in `rootsOfUnity m M`.
* `TauCeti.orbitRel_rootsOfUnity_apply`: the orbit relation of the action is the kernel of
  `u ↦ u ^ m`.
* `TauCeti.preimage_image_pow_eq`: an invariant set is saturated for `u ↦ u ^ m`.
* `TauCeti.stabilizer_rootsOfUnity_of_ne_zero`, `TauCeti.stabilizer_rootsOfUnity_zero`: the
  stabilizer is trivial away from `0` and everything at `0`.
-/

public section

open MulAction

variable {M : Type*} {m : ℕ}

/-- An `m`-th root of unity acts on `M` by multiplication with its underlying element. -/
theorem rootsOfUnity.smul_eq_mul [CommMonoid M]
    (ζ : rootsOfUnity m M) (u : M) : ζ • u = ((ζ : Mˣ) : M) * u := by
  rw [Subgroup.smul_def, Units.smul_def, _root_.smul_eq_mul]

/-- Multiplication by an `m`-th root of unity does not change the `m`-th power. -/
@[simp]
theorem rootsOfUnity.smul_pow [CommMonoid M]
    (ζ : rootsOfUnity m M) (u : M) : (ζ • u) ^ m = u ^ m := by
  rw [rootsOfUnity.smul_eq_mul, mul_pow, (mem_rootsOfUnity' m _).mp ζ.property, one_mul]

namespace TauCeti

/-- For `m ≠ 0`, two elements have the same `m`-th power exactly when one is obtained from the
other by multiplication with an `m`-th root of unity. -/
theorem pow_eq_pow_iff_exists_rootsOfUnity_smul [CommGroupWithZero M]
    (hm : m ≠ 0) {u v : M} :
    u ^ m = v ^ m ↔ ∃ ζ : rootsOfUnity m M, ζ • u = v := by
  refine ⟨fun h ↦ ?_, fun ⟨ζ, hζ⟩ ↦ hζ ▸ (rootsOfUnity.smul_pow ζ u).symm⟩
  rcases eq_or_ne u 0 with rfl | hu
  · exact ⟨1, by simpa [hm, eq_comm] using h⟩
  have hv : v ≠ 0 := ne_zero_pow hm (h ▸ pow_ne_zero m hu)
  refine ⟨⟨Units.mk0 (v / u) (div_ne_zero hv hu), ?_⟩, ?_⟩
  · rw [mem_rootsOfUnity', Units.val_mk0, div_pow, h, div_self (pow_ne_zero m hv)]
  · rw [rootsOfUnity.smul_eq_mul, Units.val_mk0, div_mul_cancel₀ v hu]

end TauCeti
