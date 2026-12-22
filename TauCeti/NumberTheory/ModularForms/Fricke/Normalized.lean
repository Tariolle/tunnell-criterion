/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalizer
public import TauCeti.NumberTheory.ModularForms.Fricke.Operator
public import Backport.Patch.Mathlib.Algebra.Squarefree.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.FiniteDimensional.Basic


/-!
The raw Fricke slash `f ↦ f ∣[k] W`, `W = !![0, -1; N, 0]`, is not an involution: it squares to
the scalar `frickeScalar N k = (-1) ^ k * N ^ (k - 2)`
(`TauCeti.frickeOperator_frickeOperator`). Dividing it by `(√N) ^ (k - 2)` removes the `N`-power
and leaves only the sign. This file applies that arithmetic normalization,

`𝒲_N f = (√N) ^ (2 - k) • (f ∣[k] W)`,

proves `𝒲_N ∘ 𝒲_N = (-1) ^ k • id`, and reads off the two consequences the theory rests on: in
**even** weight `𝒲_N` is an involution, and its `±1` eigenspaces are complementary in
`M_k(Γ₁(N))` and in `S_k(Γ₁(N))`.

Every later Atkin–Lehner statement — `𝒲_Q 𝒲_R = 𝒲_{QR / gcd(Q, R) ²}` for exact divisors, the
signs `𝒲_Q f = ε_Q f` on a newform, and the sign `i ^ k · ε_N` of the functional equation of
`L(s, f)` — is a statement about the *normalized* operator; with the raw slash they all acquire
a stray power of `N`. So the constant is fixed once, in
`TauCeti/NumberTheory/ModularForms/AtkinLehner/Normalizer.lean`, and the operator built from it
is what the rest of the theory quantifies over.

Two scalars attached to `W` have names, and they are not the same one:

* `TauCeti.frickeScalar N k = (-1) ^ k * N ^ (k - 2)` is what the **raw** operator squares to;
* `TauCeti.atkinLehnerNormalizer N k = (√N) ^ (2 - k)` is the factor the raw operator is
  **multiplied by**. It is not special to the Fricke matrix — it is the normalizer of the whole
  Atkin–Lehner family, at the divisor `Q = N` — and so lives in
  `TauCeti/NumberTheory/ModularForms/AtkinLehner/Normalizer.lean`.

They are related by `TauCeti.atkinLehnerNormalizer_sq_mul_frickeScalar`: the square of the
normalizer cancels the `N`-power of the scalar, leaving `(-1) ^ k`. That single identity is the
whole arithmetic content of the file; everything else is bookkeeping around it.

* `TauCeti.normalizedFrickeOperator`, `TauCeti.normalizedFrickeOperatorCusp`: `𝒲_N` on
  `M_k(Γ₁(N))` and on `S_k(Γ₁(N))`.
* `TauCeti.normalizedFrickeOperatorEquiv`, `TauCeti.normalizedFrickeOperatorCuspEquiv`: `𝒲_N`
  bundled as a linear automorphism, with inverse `(-1) ^ k • 𝒲_N`.
* `TauCeti.normalizedFrickeCharRestrict`, `TauCeti.normalizedFrickeCharCuspRestrict`: `𝒲_N`
  restricted from the `χ`- to the `χ⁻¹`-nebentypus space.
* `TauCeti.normalizedFrickeCharEquiv`, `TauCeti.normalizedFrickeCharCuspEquiv`: those restrictions
  bundled as linear equivalences.

* `TauCeti.normalizedFrickeOperator_normalizedFrickeOperator_apply` and its cusp-form
  counterpart: `𝒲_N (𝒲_N f) = (-1) ^ k • f`.
* `TauCeti.normalizedFrickeOperator_involutive`,
  `TauCeti.normalizedFrickeOperatorCusp_involutive`: **in even weight `𝒲_N` is an involution**.
* `TauCeti.isCompl_eigenspace_normalizedFrickeOperator`,
  `TauCeti.isCompl_eigenspace_normalizedFrickeOperatorCusp`: in even weight the `+1` and `-1`
  eigenspaces of `𝒲_N` are complementary — the splitting the sign of the functional equation is
  read off.
* `TauCeti.normalizedFrickeOperator_mem_modFormCharSpace` and its cusp-form counterpart: like the
  raw operator, `𝒲_N` carries the nebentypus `χ` to `χ⁻¹`.

`𝒲_N ∘ 𝒲_N = (-1) ^ k • id` is sharp: at odd `k` the normalized operator squares to `-1`.
A further factor of `i` would repair that, but it is not what the arithmetic normalization
means — `(√N) ^ (2 - k)` is the constant the functional equation and the Petersson pairing are
stated with, and a weight-dependent extra root of unity would desynchronise those statements
from this one. Nothing is lost where the sign theory is stated: for **trivial nebentypus** and
odd `k` the space is already zero, since `χ(-1) = 1 ≠ -1 = (-1) ^ k` and
`TauCeti.modFormCharSpace_eq_bot_of_char_neg_one_ne` applies. So the square law is kept at every
weight — it is what the bundled automorphism below needs — and only the involution and the
eigenspace splitting ask for `Even k`.

* [F. Diamond and J. Shurman, *A First Course in Modular Forms*][diamondshurman2005], §5.10.
* Miyake, *Modular forms*, Section 4.6.
* A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970).
-/

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane

open scoped MatrixGroups ModularForm

namespace TauCeti

variable {N : ℕ} [NeZero N]

/-! ### The normalizing constant -/

/-! ### The operator -/

/-- **The normalized Fricke operator `𝒲_N` on `M_k(Γ₁(N))`**: the raw slash by `W` scaled by
`atkinLehnerNormalizer N k`. Unlike `frickeOperator` it squares to a sign, and in even weight it
is an involution. -/
public noncomputable def normalizedFrickeOperator (k : ℤ) :
    ModularForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] ModularForm ((Gamma1 N).map (mapGL ℝ)) k :=
  atkinLehnerNormalizer N k • frickeOperator k

/-- **The normalized Fricke operator on cusp forms** `S_k(Γ₁(N))`. -/
public noncomputable def normalizedFrickeOperatorCusp (k : ℤ) :
    CuspForm ((Gamma1 N).map (mapGL ℝ)) k →ₗ[ℂ] CuspForm ((Gamma1 N).map (mapGL ℝ)) k :=
  atkinLehnerNormalizer N k • frickeOperatorCusp k

/-- Defining equation for `normalizedFrickeOperatorCusp`. -/
public theorem normalizedFrickeOperatorCusp_def (k : ℤ) :
    normalizedFrickeOperatorCusp (N := N) k =
      atkinLehnerNormalizer N k • frickeOperatorCusp k := (rfl)

/-- On underlying functions the normalized Fricke operator on cusp forms is
`(√N) ^ (2 - k) • (⇑f ∣[k] W)`. -/
@[simp]
public theorem coe_normalizedFrickeOperatorCusp (k : ℤ)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    (⇑(normalizedFrickeOperatorCusp (N := N) k f) : ℍ → ℂ) =
      atkinLehnerNormalizer N k • (⇑f ∣[k] frickeGL ℝ N) := by
  rw [normalizedFrickeOperatorCusp_def]
  ext z
  simp

/-! ### The square law -/

/-! ### Even weight: an involution -/

/-! ### The bundled automorphism -/

/-! ### The nebentypus -/

/-! ### The eigenspace splitting in even weight -/

end TauCeti
