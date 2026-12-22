/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
import TauCeti.NumberTheory.DirichletCharacter.Basic
public import Backport.Patch.Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.NumberTheory.DirichletCharacter.Basic
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.QExpansion


/-!
The weight and the nebentypus of a nonzero modular form determine each other's parity:
`M_k(Γ₁(N), χ) ≠ 0` forces `χ(-1) = (-1)^k`. This is the emptiness criterion that odd
weights and Eisenstein constructions consume. It is stated on the diamond operators and
character spaces of `TauCeti.NumberTheory.ModularForms.DiamondOperators`.

The mechanism is `-I`. It lies in `Γ₀(N)` at every level, and its lower-right entry is the
unit `-1`, so it represents the diamond operator `⟨-1⟩`. On the other hand `-I` acts
trivially on `ℍ` and has determinant `1`, so slashing by it is multiplication by the scalar
`(-1)^k` (`ModularForm.slash_neg_one`). Comparing the two readings gives
`⟨-1⟩ = (-1)^k` as an operator (`diamondOp_neg_one`), and hence `χ(-1) = (-1)^k` on any
nonzero element of the `χ`-eigenspace. The same comparison needs no holomorphy: it already holds
for the bare `χ`-invariant functions of `functionCharSpace`, and the statement for modular forms
is read off from there.

The criterion is one-directional: matching parities do not make the space nonzero, and
nothing here claims they do. At the degenerate levels `N ∣ 2`, where `-I` lies in `Γ₁(N)`
itself (`CongruenceSubgroup.neg_one_mem_Gamma1_iff`), the same computation kills the whole of
`M_k(Γ₁(N))` in odd weight (`ModularForm.eq_zero_of_odd_of_dvd_two`, deduced from Mathlib's
`ModularForm.eq_zero_of_neg_one_mem`). That is consistent with the parity lemma rather than
additional to it: there `-1 = 1` in `(ZMod N)ˣ`, so every `χ` has `χ(-1) = 1 ≠ -1 = (-1)^k`.

* `diamondOp_neg_one`, `diamondOpCusp_neg_one`: the diamond operator `⟨-1⟩` is the scalar
  `(-1)^k`.
* `char_neg_one_of_mem_functionCharSpace`: the parity lemma for bare functions,
  `χ(-1) = (-1)^k` for a nonzero `χ`-invariant function of weight `k`, with
  `char_neg_one_smul_of_mem_functionCharSpace` its scalar form and
  `functionCharSpace_eq_bot_of_char_neg_one_ne` its emptiness criterion.
* `char_neg_one_of_mem_modFormCharSpace`, `char_neg_one_of_mem_cuspFormCharSpace`: the parity
  lemma, `χ(-1) = (-1)^k` for a nonzero form in the `χ`-eigenspace.
* `modFormCharSpace_eq_bot_of_char_neg_one_ne`, `cuspFormCharSpace_eq_bot_of_char_neg_one_ne`:
  its contrapositive, the emptiness criterion; `char_neg_one_of_modFormCharSpace_ne_bot` and
  `char_neg_one_of_cuspFormCharSpace_ne_bot` restate the lemma on the space itself.
* `modFormCharSpace_one_eq_bot_of_odd`: there are no odd-weight forms with trivial nebentypus,
  the classical `M_k(Γ₀(N)) = 0` for odd `k`; `even_of_mem_modFormCharSpace_one_of_ne_zero` and
  `even_of_mem_cuspFormCharSpace_one_of_ne_zero` read it as the evenness of the weight of a
  nonzero form.
* `even_changeLevel_inv_mul_changeLevel_of_modFormCharSpace_ne_bot`: the quotient of the
  zero-extended nebentypes of nonzero spaces `M_k(Γ₁(N), χ)` and `M_k(Γ₁(M), ψ)` of the same
  weight, lifted to a common multiple of the levels, is even.
* `ModularForm.eq_zero_of_odd_of_dvd_two`: at the levels `N ∣ 2` all of `M_k(Γ₁(N))` vanishes
  in odd weight.

* Diamond–Shurman, *A first course in modular forms*, §5.1 (the remark following the
  definition of `M_k(N, χ)`)
* Miyake, *Modular forms*, §4.3
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups ModularForm

namespace TauCeti

variable {N : ℕ} {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}

/-! ### The diamond operator at `-1` -/

/-! ### The parity lemma -/

/-- On a `χ`-invariant function of weight `k` for `Γ₀(N)`, the scalars `χ(-1)` and `(-1)^k`
act alike: both are the slash by `-I ∈ Γ₀(N)`, read once through the nebentypus relation and
once as a scalar matrix. No analytic condition on `f` is involved. -/
theorem char_neg_one_smul_of_mem_functionCharSpace {f : ℍ → ℂ}
    (hf : f ∈ functionCharSpace k χ) : (χ (-1) : ℂ) • f = (-1 : ℂ) ^ k • f := by
  have h := slash_mapGL_eq_smul_of_mem_functionCharSpace hf (Gamma0.negOne N)
  rw [Gamma0.coe_negOne, mapGL_neg_one, ModularForm.slash_neg_one,
    Gamma0Map_toHomUnits_negOne] at h
  rw [← h]
  funext z
  simp

/-- **The parity lemma for `χ`-invariant functions.** If a nonzero function `f : ℍ → ℂ`
satisfies the weight-`k` nebentypus relation for `Γ₀(N)` and `χ`, then `χ(-1) = (-1)^k`. -/
theorem char_neg_one_of_mem_functionCharSpace {f : ℍ → ℂ} (hf : f ∈ functionCharSpace k χ)
    (hf0 : f ≠ 0) : (χ (-1) : ℂ) = (-1 : ℂ) ^ k :=
  (smul_left_inj hf0).mp (char_neg_one_smul_of_mem_functionCharSpace hf)

/-- **The parity lemma.** If `M_k(Γ₁(N), χ)` contains a nonzero form then `χ(-1) = (-1)^k`.

Equivalently: the nebentypus of a nonzero modular form has the parity of its weight. This is
`char_neg_one_of_mem_functionCharSpace` read on the underlying function. -/
theorem char_neg_one_of_mem_modFormCharSpace {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ modFormCharSpace k χ) (hf0 : f ≠ 0) : (χ (-1) : ℂ) = (-1 : ℂ) ^ k :=
  char_neg_one_of_mem_functionCharSpace ((coe_mem_functionCharSpace_iff k χ f).mpr hf)
    fun h ↦ hf0 (DFunLike.coe_injective (by simpa using h))

/-! ### The emptiness criterion -/

/-- If the parities of `χ` and `k` disagree, `M_k(Γ₁(N), χ)` is zero. -/
theorem modFormCharSpace_eq_bot_of_char_neg_one_ne (h : (χ (-1) : ℂ) ≠ (-1 : ℂ) ^ k) :
    modFormCharSpace (N := N) k χ = ⊥ :=
  Submodule.eq_bot_iff _ |>.mpr fun _f hf ↦
    not_not.mp fun hf0 ↦ h (char_neg_one_of_mem_modFormCharSpace hf hf0)

/-! ### The quotient of two nebentypes -/

/-! ### The degenerate levels `N ∣ 2` -/

end TauCeti
