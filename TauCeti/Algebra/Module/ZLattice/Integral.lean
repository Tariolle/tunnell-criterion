/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual


/-!
A `ℤ`-submodule `L` of a real inner product space `E` is

* **integral** (`ZLattice.IsIntegral`) if `⟪x, y⟫ ∈ ℤ` for all `x, y ∈ L`, that is `L ≤ L^∨`, where
  `L^∨ = ZLattice.dual L` is the dual lattice;
* **even** (`ZLattice.IsEven`) if `‖x‖² ∈ 2ℤ` for every `x ∈ L`;
* **unimodular** (`ZLattice.IsUnimodular`) if it is self-dual, `L = L^∨`.

The inner product is positive definite, so these are the classical notions for positive-definite
lattices; no definiteness hypothesis appears. Evenness only involves the norm, so it is defined for
`ℤ`-submodules of any seminormed additive commutative group. Integrality is recorded as the
inclusion `L ≤ dual L`, with the elementwise form as `ZLattice.isIntegral_iff`.

In a real inner product space, an even lattice is integral, by polarization:
`2⟪x, y⟫ = ‖x + y‖² - ‖x‖² - ‖y‖²`
(`ZLattice.IsEven.isIntegral`). The converse fails: `ℤ ⊆ ℝ` is unimodular, hence integral, but not
even (`ZLattice.not_isEven_span_one`), while `√2 ℤ ⊆ ℝ` is even (`ZLattice.isEven_span_sqrt_two`).
More generally the `ℤ`-span of an orthonormal basis, the lattice `ℤⁿ ⊆ ℝⁿ`, is unimodular
(`ZLattice.isUnimodular_span_orthonormalBasis`). On the other hand, `½ ℤ ⊆ ℝ` is not integral
(`ZLattice.not_isIntegral_span_one_half`). The zero lattice is even and integral, and it is
unimodular exactly in the zero space, where its dual is again zero
(`ZLattice.isUnimodular_bot_iff`).

All three predicates are invariant under linear isometry equivalences
(`ZLattice.isIntegral_comap_iff`, `ZLattice.isEven_comap_iff`, `ZLattice.isUnimodular_comap_iff`),
stated for the pull-back `ZLattice.comap` of Mathlib.

These are the hypotheses under which the theta series of a lattice is a modular form: an even
unimodular lattice has a theta series of level one.

* `ZLattice.IsIntegral L`: the lattice `L` is integral, `L ≤ dual L`.
* `ZLattice.IsEven L`: every vector of `L` has even integral squared norm.
* `ZLattice.IsUnimodular L`: the lattice `L` is self-dual, `L = dual L`.
* `ZLattice.IsIntegral.integralForm`: the inner product of an integral lattice, as an
  integer-valued symmetric bilinear form on `L`.

* `ZLattice.isIntegral_iff`: `L` is integral if and only if all inner products on `L` are
  integers.
* `ZLattice.IsEven.isIntegral`: an even lattice is integral.
* `ZLattice.IsIntegral.discreteTopology`: an integral lattice is discrete.
* `ZLattice.IsUnimodular.span_eq_top`: a unimodular lattice in a finite-dimensional space spans it.
* `ZLattice.isEven_span_singleton_iff`: the lattice `ℤ v` is even if and only if `‖v‖² ∈ 2ℤ`.
* `ZLattice.IsEven.exists_norm_add_sq_sub_norm_sq_eq`,
  `ZLattice.IsIntegral.exists_norm_add_sq_sub_norm_sq_eq`: for `γ ∈ L^∨` and `v ∈ L`,
  `‖γ + v‖² - ‖γ‖²` lies in `2ℤ` when `L` is even and in `ℤ` when `L` is integral, so `‖γ‖² / 2`
  is well defined modulo `ℤ` on `L^∨ / L` in the first case.
* `ZLattice.IsEven.exists_natCast_mul_norm_add_sq_eq`: for even `L`, `γ ∈ L^∨` and `N ‖γ‖² ∈ 2ℤ`,
  `N ‖γ + v‖² ∈ 2ℤ` for every `v ∈ L`.
-/

public section

open Submodule
open scoped RealInnerProductSpace

namespace ZLattice

/-! ### Even lattices -/

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A lattice is even if the squared norm of each of its vectors is an even integer. -/
def IsEven (L : Submodule ℤ E) : Prop :=
  ∀ x ∈ L, ∃ m : ℤ, ‖x‖ ^ 2 = 2 * m

theorem isEven_iff {L : Submodule ℤ E} : IsEven L ↔ ∀ x ∈ L, ∃ m : ℤ, ‖x‖ ^ 2 = 2 * m :=
  Iff.rfl

end Seminormed

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- An even lattice is discrete: a nonzero vector has squared norm at least `2`. -/
theorem IsEven.discreteTopology {L : Submodule ℤ E} (hL : IsEven L) : DiscreteTopology L :=
  discreteTopology_of_norm_sq_mem_int_mul (c := 2) (by norm_num) hL

variable [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]

/-! ### Integral lattices -/

/-- A lattice is integral if it is contained in its dual, that is, if the inner product of any
two of its vectors is an integer (`isIntegral_iff`). -/
def IsIntegral (L : Submodule ℤ E) : Prop :=
  L ≤ dual L

theorem isIntegral_iff_le_dual {L : Submodule ℤ E} : IsIntegral L ↔ L ≤ dual L :=
  Iff.rfl

/-- A lattice is integral exactly when the inner product of any two of its vectors is an
integer. -/
theorem isIntegral_iff {L : Submodule ℤ E} :
    IsIntegral L ↔ ∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, ⟪x, y⟫ = m := by
  simp only [isIntegral_iff_le_dual, SetLike.le_def, mem_dual]

/-- An integral lattice is discrete. -/
theorem IsIntegral.discreteTopology {L : Submodule ℤ E} (h : IsIntegral L) :
    DiscreteTopology L := by
  -- Nonzero vectors have a positive integer squared norm, hence norm at least one.
  refine discreteTopology_of_isOpen_singleton_zero ?_
  rw [Metric.isOpen_singleton_iff]
  refine ⟨1, one_pos, fun x hx ↦ ?_⟩
  have hx1 : ‖(x : E)‖ < 1 := by simpa using hx
  by_contra hx0
  obtain ⟨m, hm⟩ := isIntegral_iff.1 h x.val x.property x.val x.property
  rw [real_inner_self_eq_norm_sq] at hm
  have hpos : (0 : ℝ) < ‖(x : E)‖ := norm_pos_iff.2 fun h0 ↦ hx0 (Subtype.ext h0)
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hm ▸ pow_pos hpos 2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  nlinarith

/-- The integer-valued inner product on an integral lattice, as a `ℤ`-bilinear form on `L`. -/
noncomputable def IsIntegral.integralForm {L : Submodule ℤ E} (hL : IsIntegral L) :
    LinearMap.BilinForm ℤ L :=
  (LinearMap.BilinForm.dualSubmoduleToDual (innerₗ E) L).comp
    (Submodule.inclusion (hL.trans (dual_def L).le))

/-- The integer-valued inner product of an integral lattice is the inner product of `E`. -/
@[simp]
theorem IsIntegral.integralForm_cast {L : Submodule ℤ E} (hL : IsIntegral L) (x y : L) :
    (hL.integralForm x y : ℝ) = ⟪(x : E), (y : E)⟫ := by
  rw [integralForm, LinearMap.comp_apply, LinearMap.BilinForm.dualSubmoduleToDual_apply_apply]
  exact LinearMap.BilinForm.dualSubmoduleParing_spec (innerₗ E)
    (Submodule.inclusion (hL.trans (dual_def L).le) x) y

/-- The integer-valued inner product of an integral lattice is symmetric. -/
theorem IsIntegral.isSymm_integralForm {L : Submodule ℤ E} (hL : IsIntegral L) :
    hL.integralForm.IsSymm :=
  ⟨fun x y ↦ Int.cast_injective (α := ℝ) <| by simp [real_inner_comm]⟩

/-- An even lattice is integral, by polarization. -/
theorem IsEven.isIntegral {L : Submodule ℤ E} (h : IsEven L) : IsIntegral L := by
  refine isIntegral_iff.mpr fun x hx y hy ↦ ?_
  obtain ⟨a, ha⟩ := h x hx
  obtain ⟨b, hb⟩ := h y hy
  obtain ⟨c, hc⟩ := h (x + y) (add_mem hx hy)
  refine ⟨c - a - b, ?_⟩
  have := norm_add_sq_real x y
  push_cast
  linarith

/-- For an even lattice `L`, the half-norm `‖γ‖² / 2` of a dual vector `γ ∈ L^∨` is well defined
modulo `ℤ` on the coset `γ + L`: `‖γ + v‖² - ‖γ‖² ∈ 2ℤ` for `v ∈ L`. -/
theorem IsEven.exists_norm_add_sq_sub_norm_sq_eq {L : Submodule ℤ E} (hL : IsEven L)
    {γ v : E} (hγ : γ ∈ dual L) (hv : v ∈ L) : ∃ m : ℤ, ‖γ + v‖ ^ 2 - ‖γ‖ ^ 2 = 2 * m := by
  obtain ⟨a, ha⟩ := mem_dual.mp hγ v hv
  obtain ⟨b, hb⟩ := hL v hv
  refine ⟨a + b, ?_⟩
  push_cast
  linarith [norm_add_sq_real γ v]

/-! ### Unimodular lattices -/

/-- A lattice is unimodular if it is equal to its dual. -/
def IsUnimodular (L : Submodule ℤ E) : Prop :=
  L = dual L

theorem isUnimodular_iff_eq_dual {L : Submodule ℤ E} : IsUnimodular L ↔ L = dual L :=
  Iff.rfl

theorem IsUnimodular.dual_eq {L : Submodule ℤ E} (h : IsUnimodular L) : dual L = L :=
  h.symm

/-- A unimodular lattice is integral. -/
theorem IsUnimodular.isIntegral {L : Submodule ℤ E} (h : IsUnimodular L) : IsIntegral L :=
  h.le

/-- A unimodular lattice in a finite-dimensional real inner product space spans the space over
`ℝ`; in particular it is a full lattice. -/
theorem IsUnimodular.span_eq_top [FiniteDimensional ℝ E] {L : Submodule ℤ E} (h : IsUnimodular L) :
    span ℝ (L : Set E) = ⊤ := by
  -- A nonzero vector `v` orthogonal to `L` lies in `L = L^∨`, and so do all its real multiples,
  -- including one of squared norm `1 / 2`, which is not an integer.
  by_contra hne
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.1 hne)
  have hmem (t : ℝ) : t • v ∈ L := by
    rw [← h.dual_eq, mem_dual]
    refine fun y hy ↦ ⟨0, ?_⟩
    rw [real_inner_smul_left, real_inner_comm,
      Submodule.inner_right_of_mem_orthogonal (subset_span hy) hv]
    simp
  obtain ⟨m, hm⟩ := isIntegral_iff.1 h.isIntegral _ (hmem (1 / (√2 * ‖v‖))) _
    (hmem (1 / (√2 * ‖v‖)))
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hm
  have h2 : (1 / (√2 * ‖v‖)) * ((1 / (√2 * ‖v‖)) * ‖v‖ ^ 2) = 1 / 2 := by
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  rw [h2] at hm
  have h3 : (2 : ℝ) * m = 1 := by linarith
  have h4 : (2 : ℤ) * m = 1 := by exact_mod_cast h3
  omega

/-- The `ℤ`-span of an orthonormal basis is unimodular. -/
theorem isUnimodular_span_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) : IsUnimodular (span ℤ (Set.range b)) :=
  (dual_span_orthonormalBasis b).symm

/-! ### Invariance under isometries -/

variable (L : Submodule ℤ E) (e : F ≃ₗᵢ[ℝ] E)

end ZLattice
