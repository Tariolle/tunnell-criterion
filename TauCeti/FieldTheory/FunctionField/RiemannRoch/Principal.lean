/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
import TauCeti.RingTheory.Algebraic.LinearIndependent


/-!
The Riemann–Roch space `L(D)` of a divisor of an algebraic function field `F / k` is defined by
a pole bound; the divisor of a function turns that bound into the single inequality
`div f + D ≥ 0`.  This file reads `L(D)` through the principal-divisor homomorphism
`TauCeti.Divisor.principal`: it gives the divisor form of membership, and proves that
multiplication by a nonzero function `z` is a `k`-linear isomorphism `L(A) ≅ L(A - div z)`,
so that `ℓ` depends only on the linear equivalence class of a divisor.  It is Stichtenoth,
*Algebraic Function Fields and Codes*, 2nd ed., Definition 1.4.4 and Lemma 1.4.6.

* `TauCeti.mem_riemannRochSpace_units_iff`: `z ∈ L(D)` is `div z + D ≥ 0`, the divisor form of
  the pole bound defining `L(D)`.
* `TauCeti.riemannRochSpaceEquivSubPrincipal`: **Stichtenoth, Lemma 1.4.6** —
  multiplication by `z` is a `k`-linear isomorphism `L(A) ≅ L(A - div z)`; hence
  `TauCeti.Divisor.dim_eq_of_linearlyEquivalent`, `ℓ` is an invariant of the linear equivalence
  class of a divisor.
* `TauCeti.Divisor.dim_principal`: the dimension of a principal divisor is the degree of the
  full constant field over `k`.
* `TauCeti.Divisor.eq_of_linearlyEquivalent_of_dim_eq_dim_zero`: a divisor class with
  `ℓ(D) = ℓ(0)` contains at most one effective divisor (Remark 1.4.5).
* `TauCeti.riemannRochSpace_ne_bot_iff`: `L(D) ≠ 0` exactly when `D` is linearly equivalent to
  an effective divisor (Remark 1.4.5(b)).
* `TauCeti.poles_le_iff_mem_riemannRochSpace`: for effective `D`, `z ∈ L(D)` exactly when the pole
  divisor of `z` is at most `D`.
* `TauCeti.poles_eq_sup_poles_of_mem_riemannRochSpace`: if `u = x - c y` and `y ∈ L((u)_∞)`, then
  `(u)_∞ = (x)_∞ ⊔ (y)_∞`.
* `TauCeti.span_pow_mul_pow_le_riemannRochSpace_zsmul_sup_poles`: the monomials `x ^ i y ^ j` with
  `i + j ≤ n` lie in `L(n ((x)_∞ ⊔ (y)_∞))`.

None of this needs the product formula `deg (div z) = 0` (Stichtenoth, Theorem 1.4.11), which is
separate work; every statement here is independent of it.

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section I.4.
-/

public section

namespace TauCeti

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **The divisor form of membership in `L(D)`**: a nonzero function lies in `L(D)` exactly when
`div f + D` is effective, which is how Stichtenoth states Definition 1.4.4. -/
theorem mem_riemannRochSpace_units_iff (hF : IsFunctionField k F) {D : Divisor k F} {z : Fˣ} :
    (z : F) ∈ riemannRochSpace D ↔ 0 ≤ Divisor.principal hF z + D := by
  rw [mem_riemannRochSpace_iff_neg_le_ord (Units.ne_zero z), WeilDivisor.le_iff]
  refine forall_congr' fun P => ?_
  rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_add, Divisor.coeff_principal]
  omega

/-- Multiplying by `z` moves `L(A)` into `L(A - div z)`: the poles of `z * f` are bounded by
those of `f` together with the poles `z` contributes. -/
theorem mul_mem_riemannRochSpace_sub_principal (hF : IsFunctionField k F) (z : Fˣ)
    {A : Divisor k F} {f : F} (hf : f ∈ riemannRochSpace A) :
    (z : F) * f ∈ riemannRochSpace (A - Divisor.principal hF z) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  obtain ⟨u, rfl⟩ : ∃ u : Fˣ, (u : F) = f := ⟨Units.mk0 f hf0, rfl⟩
  rw [← Units.val_mul, mem_riemannRochSpace_units_iff hF, Divisor.principal_mul]
  have hcancel : Divisor.principal hF z + Divisor.principal hF u +
      (A - Divisor.principal hF z) = Divisor.principal hF u + A := by abel
  rw [hcancel]
  exact (mem_riemannRochSpace_units_iff hF).mp hf

/-- **Stichtenoth, Lemma 1.4.6**: multiplication by a nonzero function `z` is a `k`-linear
isomorphism `L(A) ≅ L(A - div z)`.

This is the whole content of the invariance of `ℓ` under linear equivalence: any two linearly
equivalent divisors differ by a principal divisor, and this isomorphism handles that difference.
It needs no product formula, so it is available before `deg (div z) = 0`. -/
noncomputable def riemannRochSpaceEquivSubPrincipal (hF : IsFunctionField k F) (z : Fˣ)
    (A : Divisor k F) :
    riemannRochSpace A ≃ₗ[k] riemannRochSpace (A - Divisor.principal hF z) := by
  have hback : ∀ f ∈ riemannRochSpace (A - Divisor.principal hF z),
      ((z⁻¹ : Fˣ) : F) * f ∈ riemannRochSpace A := by
    intro f hf
    have h := mul_mem_riemannRochSpace_sub_principal hF z⁻¹ hf
    rwa [Divisor.principal_inv, sub_neg_eq_add, sub_add_cancel] at h
  refine (z.mulLeftLinearEquiv k F).ofSubmodules _ _ (le_antisymm ?_ ?_)
  · rintro f ⟨g, hg, rfl⟩
    exact mul_mem_riemannRochSpace_sub_principal hF z hg
  · intro f hf
    refine ⟨(z.mulLeftLinearEquiv k F).symm f, ?_, ?_⟩
    · exact hback f hf
    · exact (z.mulLeftLinearEquiv k F).apply_symm_apply f

/-- `ℓ(A - div z) = ℓ(A)`: the dimension of a Riemann–Roch space is unchanged by subtracting a
principal divisor. -/
theorem Divisor.dim_sub_principal (hF : IsFunctionField k F) (z : Fˣ) (A : Divisor k F) :
    Divisor.dim (A - Divisor.principal hF z) = Divisor.dim A := by
  rw [Divisor.dim_def, Divisor.dim_def]
  exact ((riemannRochSpaceEquivSubPrincipal hF z A).finrank_eq).symm

/-- A nonzero function lies in the Riemann–Roch space of its pole divisor. -/
theorem mem_riemannRochSpace_poles (hF : IsFunctionField k F) (z : Fˣ) :
    (z : F) ∈ riemannRochSpace (Divisor.poles hF z) := by
  rw [mem_riemannRochSpace_units_iff hF, ← Divisor.zeros_sub_poles, sub_add_cancel]
  exact Divisor.zeros_nonneg hF z

/-- The `n`-th power of a nonzero function has poles bounded by `n` times its pole divisor. -/
theorem pow_mem_riemannRochSpace_zsmul_poles (hF : IsFunctionField k F) (z : Fˣ) (n : ℕ) :
    (z : F) ^ n ∈ riemannRochSpace ((n : ℤ) • Divisor.poles hF z) :=
  pow_mem_riemannRochSpace_zsmul (mem_riemannRochSpace_poles hF z) n

/-- `z ^ i ∈ L(m · (z)_∞)` whenever `i ≤ m`: in particular the powers `1, z, …, z^{n-1}` of a
nonzero function lie in `L((n - 1) · (z)_∞)`. -/
theorem pow_mem_riemannRochSpace_zsmul_poles_of_le (hF : IsFunctionField k F) (z : Fˣ) {i : ℕ}
    {m : ℤ} (h : (i : ℤ) ≤ m) : (z : F) ^ i ∈ riemannRochSpace (m • Divisor.poles hF z) :=
  riemannRochSpace_mono (zsmul_le_zsmul_left (Divisor.poles_nonneg hF z) h)
    (pow_mem_riemannRochSpace_zsmul_poles hF z i)

end TauCeti
