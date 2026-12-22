/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cusp
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.DiscriminantGroup
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic


/-!
Let `L` be a discrete subgroup of a finite-dimensional real normed space `E` and `γ : E`. Grouping
the terms of the theta series `θ_{γ+L}(τ) = ∑_{v ∈ L} exp (π i ‖γ + v‖² τ)` by the squared norm
`‖γ + v‖²` writes it as a power series in a `q`-parameter, with the representation numbers
`r_{γ+L}(t) = #{v ∈ L | ‖γ + v‖² = t}` (`ZLattice.cosetRepresentationNumber`) as coefficients.
This needs the squared norms to lie in a discrete progression: if `h ‖γ + v‖² ∈ 2ℤ` for every
`v ∈ L`, for some `h > 0`, then with `q_h = exp (2 π i τ / h)`
`θ_{γ+L}(τ) = ∑_{m ≥ 0} r_{γ+L}(2m / h) q_h^m`,
since the term of `v` is `q_h^m` for `m = h ‖γ + v‖² / 2`, and the vectors with a given `m` form
the finite shell of squared norm `2m / h`. By uniqueness of `q`-expansion coefficients, the
coefficients of `qExpansion h (θ_{γ+L})` are these representation numbers.

The three cases of interest are the following.

* For an **even** lattice `L` (`h = 1`), in `q = exp (2 π i τ)`,
  `Θ_L(τ) = ∑_{m ≥ 0} r_L(2m) q^m`: the `m`-th coefficient counts the vectors of half-norm `m`.
  This is the expansion compared with the `q`-expansions of `E₄`, `Δ` and the other level-one
  modular forms.
* For an **integral** lattice `L` (`h = 2`), in `q^{1/2} = exp (π i τ)`,
  `Θ_L(τ) = ∑_{m ≥ 0} r_L(m) q^{m/2}`, the shape of the expansion of `jacobiTheta`.
* For an even lattice `L`, `γ ∈ L^∨` and a positive multiple `N` of `level L` (in particular
  `N = level L` when `L` is a full lattice), in `q_N = exp (2 π i τ / N)`,
  `θ_{γ+L}(τ) = ∑_{m ≥ 0} r_{γ+L}(2m / N) q_N^m`, and on the discriminant group `A_L`,
  `θ_δ(τ) = ∑_{m ≥ 0} r_δ(2m / N) q_N^m`. For an even full lattice, the coefficient of `q_N^m`
  vanishes unless `m mod N` maps to `q_L(δ)` under `ZMod.toRatAddCircle N`
  (`ZLattice.IsEven.qExpansion_level_thetaCoset_coeff_eq_zero`,
  `ZLattice.IsEven.qExpansion_level_thetaCosetClass_coeff_eq_zero`). This support condition
  describes the expansion at the cusp `∞` only; the analysis at the other cusps also needs the
  theta transformation formulas.

* `ZLattice.hasSum_thetaCoset_qParam`, `ZLattice.qExpansion_thetaCoset_coeff`: the expansion
  of `θ_{γ+L}` in `q_h` when `h ‖γ + v‖² ∈ 2ℤ` for all `v ∈ L`, and its coefficients.
* `ZLattice.IsEven.hasSum_thetaSeries_qParam`, `ZLattice.IsEven.qExpansion_thetaSeries_coeff`:
  `Θ_L = ∑ r_L(2m) q^m` for even `L`.
* `ZLattice.IsIntegral.hasSum_thetaSeries_qParam_two`,
  `ZLattice.IsIntegral.qExpansion_two_thetaSeries_coeff`: `Θ_L = ∑ r_L(m) q^{m/2}` for integral
  `L`.
* `ZLattice.IsEven.hasSum_thetaCoset_qParam`, `ZLattice.IsEven.qExpansion_thetaCoset_coeff`,
  `ZLattice.IsEven.hasSum_thetaCoset_level_qParam`,
  `ZLattice.IsEven.qExpansion_level_thetaCoset_coeff`: `θ_{γ+L} = ∑ r_{γ+L}(2m / N) q_N^m` for
  even `L` and `γ ∈ L^∨`, including at `N = level L` and on `DiscriminantGroup L`.
* `ZLattice.IsEven.qExpansion_thetaCoset_coeff_eq_zero`,
  `ZLattice.IsEven.qExpansion_level_thetaCoset_coeff_eq_zero`,
  `ZLattice.IsEven.qExpansion_level_thetaCosetClass_coeff_eq_zero`: that coefficient vanishes
  outside the residue class of `q_L(γ)` modulo `N`.

* J.-P. Serre, *A Course in Arithmetic*, Ch. VII §6.
* W. Ebeling, *Lattices and Codes*, 3rd ed., Springer, 2013, Chapter 3.
-/

public section

open Complex Function
open UpperHalfPlane (qExpansion ofComplex)
open scoped Real UpperHalfPlane

namespace ZLattice

section Normed

variable {E : Type*} [NormedAddCommGroup E] {L : Submodule ℤ E} {γ : E} {h : ℝ}

/-- The squared norms of an even lattice satisfy the hypothesis of the expansion in
`q = exp (2 π i τ)`. -/
private theorem IsEven.exists_one_mul_norm_zero_add_sq_eq (hL : IsEven L) {v : E} (hv : v ∈ L) :
    ∃ m : ℤ, 1 * ‖0 + v‖ ^ 2 = 2 * m := by
  obtain ⟨m, hm⟩ := isEven_iff.mp hL v hv
  exact ⟨m, by rw [zero_add, one_mul, hm]⟩

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable [DiscreteTopology L] in
/-- **The `q`-expansion of a coset theta series.** If `h ‖γ + v‖² ∈ 2ℤ` for every `v ∈ L`, with
`h > 0`, then `θ_{γ+L}(τ) = ∑_{m ≥ 0} r_{γ+L}(2m / h) q_h^m` with `q_h = exp (2 π i τ / h)`. -/
theorem hasSum_thetaCoset_qParam (hh : 0 < h)
    (hnorm : ∀ v ∈ L, ∃ m : ℤ, h * ‖γ + v‖ ^ 2 = 2 * m) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (cosetRepresentationNumber L γ (2 * m / h) : ℂ) •
      Periodic.qParam h τ ^ m) (thetaCoset L γ τ) := by
  -- The term of index `v` is `q_h ^ g v`, where `g v = h ‖γ + v‖² / 2 ∈ ℕ`.
  let g : L → ℕ := fun v ↦ ⌊h * ‖γ + (v : E)‖ ^ 2 / 2⌋₊
  have hg (v : L) : h * ‖γ + (v : E)‖ ^ 2 = 2 * g v := by
    obtain ⟨m, hm⟩ := hnorm v v.property
    have hm0 : 0 ≤ m := by
      have : (0 : ℝ) ≤ 2 * m := hm ▸ by positivity
      exact_mod_cast (by linarith : (0 : ℝ) ≤ m)
    lift m to ℕ using hm0
    have : g v = m := by
      simp only [g, hm]
      push_cast
      rw [mul_div_cancel_left₀ _ two_ne_zero, Nat.floor_natCast]
    rw [this, hm]
    norm_cast
  -- Group the terms by the value of `g`; the fibre of `g` over `m` is the shell of `2m / h`.
  have hfib (m : ℕ) : Subtype.val '' (g ⁻¹' {m}) = cosetShell L γ (2 * m / h) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, mem_cosetShell]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v.property, ?_⟩
      rw [eq_div_iff hh.ne', mul_comm, hg v, hv]
    · rintro ⟨hx, hxt⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      have h2 : (2 : ℝ) * g ⟨x, hx⟩ = 2 * m := by
        rw [← hg, hxt, mul_div_cancel₀ _ hh.ne']
      exact_mod_cast (mul_right_injective₀ (two_ne_zero : (2 : ℝ) ≠ 0) h2 :)
  rw [thetaCoset_apply]
  refine ((summable_thetaCoset L γ τ).hasSum.tsum_fiberwise g).congr_fun fun m ↦ ?_
  rw [tsum_congr (fun v : g ⁻¹' {m} ↦ ?_), tsum_const, cosetRepresentationNumber_def,
    ← hfib, Set.ncard_image_of_injective _ Subtype.val_injective, Nat.card_coe_set_eq,
    ← Nat.cast_smul_eq_nsmul ℂ]
  rw [TauCeti.Periodic.exp_pi_mul_I_mul_eq_qParam_pow hh.ne' (hg v),
    Set.mem_singleton_iff.mp v.property]

variable [DiscreteTopology L] in
/-- The coefficients of the `q`-expansion of a coset theta series: if `h ‖γ + v‖² ∈ 2ℤ` for every
`v ∈ L`, with `h > 0`, the `m`-th coefficient of the expansion of `θ_{γ+L}` in
`q_h = exp (2 π i τ / h)` is `r_{γ+L}(2m / h)`. -/
theorem qExpansion_thetaCoset_coeff (hh : 0 < h)
    (hnorm : ∀ v ∈ L, ∃ m : ℤ, h * ‖γ + v‖ ^ 2 = 2 * m) (m : ℕ) :
    (qExpansion h (thetaCoset L γ)).coeff m = cosetRepresentationNumber L γ (2 * m / h) :=
  (TauCeti.UpperHalfPlane.qExpansion_coeff_unique hh
    (UpperHalfPlane.analyticAt_cuspFunction_zero hh
      (UpperHalfPlane.periodic_comp_ofComplex (thetaCoset_vadd_eq_self L γ hnorm))
      (mdifferentiable_thetaCoset L γ) (isBoundedAtImInfty_thetaCoset L γ))
    (hasSum_thetaCoset_qParam hh hnorm) m).symm

/-! ### Even lattices -/

namespace IsEven

/-- The coefficients of the `q`-expansion of the theta series of an even lattice: the `m`-th
coefficient in `q = exp (2 π i τ)` is the number `r_L(2m)` of vectors of half-norm `m`. -/
theorem qExpansion_thetaSeries_coeff (hL : IsEven L) (m : ℕ) :
    (qExpansion 1 (thetaSeries L)).coeff m = representationNumber L (2 * m) := by
  have := hL.discreteTopology
  rw [← thetaCoset_zero,
    qExpansion_thetaCoset_coeff one_pos (fun _ hv ↦ hL.exists_one_mul_norm_zero_add_sq_eq hv) m,
    cosetRepresentationNumber_zero_left, div_one]

end IsEven

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Submodule ℤ E} {γ : E}

variable [FiniteDimensional ℝ E]

/-! ### Integral lattices -/

namespace IsIntegral

end IsIntegral

/-! ### Coset theta series of even lattices -/

namespace IsEven

section FullLattice

variable [DiscreteTopology L] [IsZLattice ℝ L]

end FullLattice

end IsEven

end InnerProduct

end ZLattice
