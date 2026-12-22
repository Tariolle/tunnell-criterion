/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import Mathlib.Data.ZMod.QuotientGroup
public import TauCeti.NumberTheory.ModularForms.Norm.Trace
public import Mathlib.Data.ENat.BigOperators
public import TauCeti.NumberTheory.ModularForms.QExpansion.Order
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.NumberTheory.Modular
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
public import TauCeti.NumberTheory.Modular.Orbits
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
public import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.Submonoid.MulAction
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.IterateAct
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Analysis.Meromorphic.NormalForm
public import TauCeti.NumberTheory.ModularForms.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import TauCeti.NumberTheory.Modular.ConjugateTranslation
import Mathlib.Algebra.GCDMonoid.Nat
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.NormTrace


/-!
At the cusp `γ ∞ = a / c` represented by `γ = [a,b;c,d] ∈ SL₂(ℤ)`, the width of `Γ₀(N)` is
`TauCeti.cuspWidthGamma0 N γ = N / gcd(N,c²)`. The formula holds at every positive level and
every integral representative, including infinity and negative denominators. Since
`-I ∈ Γ₀(N)`, the full-coset translation width is also the classical projective cusp width.

The translation-membership criterion is stated for integer exponents, and the
width formula uses the existing `CuspTranslationOrbit` carrier. This supplies the
arithmetic width in the cusp q-parameter and in the ramification of the finite
map from level `N` to level one.

The conjugate `γ T^w γ⁻¹ = [1 - wac, wa²; -wc², 1 + wac]` by `w = cuspWidthGamma0 N γ` is the
element `TauCeti.cuspGeneratorGamma0 N γ` of `Γ₀(N)`. It fixes `γ ∞`, and it acts in the
coordinate `γ⁻¹ z` as the translation by `w`. The width and the lower-right entry of the
generator modulo `N` depend only on the `Γ₀(N)`-orbit of the cusp (see also
`TauCeti.cuspWidthGamma0_eq_of_cuspOrbitOfSL2Z_eq`).

* `TauCeti.cuspWidthGamma0`: the width `N / gcd(N,c²)` of the cusp `γ ∞`.
* `TauCeti.conj_T_zpow_mem_Gamma0_iff_cuspWidthGamma0_dvd`: the translations in `Γ₀(N)` fixing
  `γ ∞` are the powers of `T` with exponent divisible by the width.
* `TauCeti.cuspGeneratorGamma0`: the element `γ T^w γ⁻¹` of `Γ₀(N)`.
* `TauCeti.cuspWidthGamma0_mul_mul` and `TauCeti.Gamma0Map_cuspGeneratorGamma0_mul_mul`: the
  width and the lower-right entry of the generator modulo `N` are unchanged when `γ` is multiplied
  on the left by an element of `Γ₀(N)` and on the right by an element fixing `∞`.

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, §2.4.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti

/-- **The width of the cusp `γ ∞` of `Γ₀(N)`**: `N / gcd(N,c²)` for `c = γ₁₀` the lower-left
entry of `γ`, so that `γ ∞ = a / c`. At positive level, the translations in `Γ₀(N)` fixing
`γ ∞` are the conjugates `γ Tʲ γ⁻¹` with `j` a multiple of the width
(`conj_T_zpow_mem_Gamma0_iff_cuspWidthGamma0_dvd`). At level `0` the width is `0`
(`cuspWidthGamma0_zero`). -/
def cuspWidthGamma0 (N : ℕ) (γ : SL(2, ℤ)) : ℕ :=
  N / Nat.gcd N ((γ 1 0).natAbs ^ 2)

/-- The width of a cusp is positive at positive level. -/
theorem cuspWidthGamma0_pos (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) : 0 < cuspWidthGamma0 N γ :=
  Nat.div_pos (Nat.gcd_le_left _ (NeZero.pos N)) (Nat.gcd_pos_of_pos_left _ (NeZero.pos N))

/-- The width times the square of the cusp denominator is a multiple of the level. -/
theorem natCast_dvd_cuspWidthGamma0_mul_sq (N : ℕ) (γ : SL(2, ℤ)) :
    (N : ℤ) ∣ cuspWidthGamma0 N γ * γ 1 0 ^ 2 := by
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, cuspWidthGamma0]
  have h := mul_dvd_mul_left (N / Nat.gcd N ((γ 1 0).natAbs ^ 2))
    (Nat.gcd_dvd_right N ((γ 1 0).natAbs ^ 2))
  rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at h

/-- For a divisor `δ` of the level, the width `w` of the cusp `γ ∞ = a / c` of `Γ₀(N)` times
`gcd(δ, c)²` is a multiple of `δ`. So `w gcd(δ, c)² / δ` is an integer, and `e(gcd(δ, c)² τ / δ)`
is an integral power of the local parameter `e(τ / w)` of the cusp. -/
theorem dvd_cuspWidthGamma0_mul_gcd_sq {N δ : ℕ} (hδ : δ ∣ N) (γ : SL(2, ℤ)) :
    δ ∣ cuspWidthGamma0 N γ * Nat.gcd δ (γ 1 0).natAbs ^ 2 := by
  have h₁ : δ ∣ cuspWidthGamma0 N γ * (γ 1 0).natAbs ^ 2 :=
    hδ.trans (by simpa [Int.natAbs_mul, Int.natAbs_pow] using
      Int.natAbs_dvd_natAbs.mpr (natCast_dvd_cuspWidthGamma0_mul_sq N γ))
  have h₂ : δ ∣ cuspWidthGamma0 N γ * δ ^ 2 := (dvd_pow_self δ two_ne_zero).mul_left _
  simpa [Nat.gcd_mul_left, Nat.pow_gcd_pow, Nat.gcd_comm] using Nat.dvd_gcd h₁ h₂

namespace ModularForm

end ModularForm

end TauCeti
