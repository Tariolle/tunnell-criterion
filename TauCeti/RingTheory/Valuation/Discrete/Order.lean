/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.RingTheory.Valuation.Extension
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
This file packages the additive order attached to a `ℤᵐ⁰`-valued valuation and develops the
facts that do not depend on a choice of constant field. The convention is
`ord_v f = -log (v f)`, so a uniformizer of a surjective valuation has order one.
The definition, characteristic lemmas, multiplication and addition laws apply to valuations on
rings, using nonzero valuation values to exclude the support where necessary. Finite products
require commutativity. Equivalence comparisons and the characterization of uniformizers also
apply to rings: for a rank-one discrete valuation, a uniformizer is an element of order `-log γ`,
where `γ` is the generator below `1` of the value group. On a ring the valuation need not attain
`γ` (the `t`-adic valuation on `k[t², t³]`), so a uniformizer need not exist. Inverse and
quotient laws are stated on division rings; valuation-subring results are stated on fields.
When the value group is all of `ℤᵐ⁰ˣ`, for instance for a valuation onto `ℤᵐ⁰`, its generator
below `1` is `exp (-1)`, so uniformizers are the elements of order one; the valuation need not
attain `exp (-1)` for this. A valuation from a division ring that attains `exp (-1)` is onto
`ℤᵐ⁰`, as `exp (-1)` generates `ℤᵐ⁰ˣ`. The underlying facts about monoid-with-zero homomorphisms
are in `TauCeti.Algebra.GroupWithZero.Range`. The facts about surjective valuations that do not
involve the order are in `TauCeti.RingTheory.Valuation.Surjective` and the files it points to.
As `WithZero.log 0 = 0`, the order has the junk value `ord_v f = 0` whenever `v f = 0`.
On a division ring, `v f = 0` is equivalent to `f = 0`; hypotheses excluding zero are
included where necessary.
Along a field extension, a ramification formula `ord_w = e · ord_v` with `e > 0` makes `w` an
extension of `v` in the sense of `Valuation.HasExtension`
(`Valuation.HasExtension.of_ord_algebraMap_eq_mul`).
-/

public section

open scoped WithZero

open MonoidWithZeroHom

namespace Valuation

section Ring

variable {F : Type*} [Ring F]

/-- The additive order attached to a `ℤᵐ⁰`-valued valuation, given by its negative logarithm.
A uniformizer of a surjective valuation has order one. The order has the junk value zero
whenever the valuation vanishes, in particular at zero. -/
noncomputable def ord (v : _root_.Valuation F ℤᵐ⁰) (f : F) : ℤ :=
  -WithZero.log (v f)

theorem ord_def (v : _root_.Valuation F ℤᵐ⁰) (f : F) : ord v f = -WithZero.log (v f) :=
  (rfl)

/-- The order function commutes with restriction along a ring homomorphism. -/
@[simp]
theorem ord_comap {K : Type*} [Ring K] (v : _root_.Valuation F ℤᵐ⁰) (f : K →+* F)
    (x : K) : ord (v.comap f) x = ord v (f x) := by
  rw [ord_def, ord_def, _root_.Valuation.comap_apply]

/-- The order has its junk value zero on the valuation support. -/
theorem ord_eq_zero_of_map_eq_zero (v : _root_.Valuation F ℤᵐ⁰) {f : F} (hf : v f = 0) :
    ord v f = 0 := by
  simp [ord_def, hf]

/-- Nonzero order excludes the valuation support. -/
theorem valuation_ne_zero_of_ord_ne_zero (v : _root_.Valuation F ℤᵐ⁰) {f : F}
    (hf : ord v f ≠ 0) : v f ≠ 0 :=
  fun h ↦ hf (ord_eq_zero_of_map_eq_zero v h)

@[simp]
theorem ord_zero (v : _root_.Valuation F ℤᵐ⁰) : ord v 0 = 0 :=
  ord_eq_zero_of_map_eq_zero v (map_zero v)

@[simp]
theorem ord_one (v : _root_.Valuation F ℤᵐ⁰) : ord v 1 = 0 := by
  simp [ord_def]

@[simp]
theorem ord_pow (v : _root_.Valuation F ℤᵐ⁰) (f : F) (n : ℕ) :
    ord v (f ^ n) = n * ord v f := by
  simp [ord_def, map_pow, WithZero.log_pow, mul_neg]

/-- Outside the valuation support, the valuation is recovered from the order as
`exp (-ord v f)`. -/
theorem valuation_eq_exp_neg_ord (v : _root_.Valuation F ℤᵐ⁰) {f : F} (hf : v f ≠ 0) :
    v f = WithZero.exp (-ord v f) := by
  rw [ord_def, neg_neg, WithZero.exp_log hf]

/-- Outside the valuation support, `ord v f = n` exactly when `v f = exp (-n)`. -/
theorem ord_eq_iff_valuation_eq_exp_neg (v : _root_.Valuation F ℤᵐ⁰) {f : F}
    (hf : v f ≠ 0) {n : ℤ} : ord v f = n ↔ v f = WithZero.exp (-n) := by
  rw [valuation_eq_exp_neg_ord v hf, WithZero.exp_inj, neg_inj]

/-- **Every integer is an order** when the valuation is surjective onto `ℤᵐ⁰`: an element of
valuation `exp (-n)` has order `n`. -/
theorem ord_surjective (v : _root_.Valuation F ℤᵐ⁰) (hv : Function.Surjective v) :
    Function.Surjective (ord v) := fun n => by
  obtain ⟨f, hf⟩ := hv (WithZero.exp (-n))
  exact ⟨f, by simp [ord_def, hf]⟩

/-- **Uniformizers are the elements of order `-log γ`** for a rank-one discrete
`ℤᵐ⁰`-valuation, where `γ` is the generator below `1` of its value group. As `γ < 1`, this order
is positive, so elements of the valuation support, of junk order zero, do not qualify. -/
theorem isUniformizer_iff_ord_eq_neg_log_generator (v : _root_.Valuation F ℤᵐ⁰)
    [v.IsRankOneDiscrete] {t : F} :
    v.IsUniformizer t ↔ ord v t = -WithZero.log (IsRankOneDiscrete.generator v : ℤᵐ⁰) := by
  rw [IsUniformizer.iff]
  refine ⟨fun ht ↦ by rw [ord_def, ht], fun ht ↦ ?_⟩
  have hg := IsRankOneDiscrete.generator_ne_zero v
  have hpos : 0 < -WithZero.log (IsRankOneDiscrete.generator v : ℤᵐ⁰) := by
    rw [neg_pos, ← WithZero.log_one, WithZero.log_lt_log hg one_ne_zero]
    exact Units.val_lt_val.mpr (IsRankOneDiscrete.generator_lt_one v)
  have ht0 : v t ≠ 0 := valuation_ne_zero_of_ord_ne_zero v (ht ▸ hpos.ne')
  rwa [ord_eq_iff_valuation_eq_exp_neg v ht0, neg_neg, WithZero.exp_log hg] at ht

/-- **The generator of a full value group is `exp (-1)`**: for a discrete `ℤᵐ⁰`-valuation whose
value group is all of `ℤᵐ⁰ˣ`, the generator below `1` is the generator `exp (-1)` of `ℤᵐ⁰ˣ` below
`1`. Unlike Mathlib's `IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range`, the valuation
need not attain `exp (-1)`, which on a ring it may not (the `t`-adic valuation on `k[t², t³]`). -/
theorem IsRankOneDiscrete.generator_eq_exp_neg_one_of_valueGroup_eq_top
    {v : _root_.Valuation F ℤᵐ⁰} [v.IsRankOneDiscrete] (hv : v.valueGroup = ⊤) :
    IsRankOneDiscrete.generator v = Units.mk0 (WithZero.exp (-1)) WithZero.exp_ne_zero := by
  have : Nontrivial v.valueGroup := (Subgroup.nontrivial_iff_ne_bot _).mpr (hv ▸ top_ne_bot)
  rw [← IsRankOneDiscrete.valueGroup_genLTOne_eq_generator]
  exact (LinearOrderedCommGroup.Subgroup.genLTOne_unique _ (Units.val_lt_val.mp <| by simp)
    (TauCeti.zpowers_mk0_exp_neg_one_eq_top.trans hv.symm)).symm

/-- **Uniformizers are the elements of order one** for a discrete `ℤᵐ⁰`-valuation with full value
group: the generator below `1` of its value group is then `exp (-1)`. The valuation need not attain
`exp (-1)`; on a ring it may not, and then neither side holds for any element. -/
theorem isUniformizer_iff_ord_eq_one_of_valueGroup_eq_top (v : _root_.Valuation F ℤᵐ⁰)
    [v.IsRankOneDiscrete] (hv : v.valueGroup = ⊤) {t : F} :
    v.IsUniformizer t ↔ ord v t = 1 := by
  rw [isUniformizer_iff_ord_eq_neg_log_generator,
    IsRankOneDiscrete.generator_eq_exp_neg_one_of_valueGroup_eq_top hv, Units.val_mk0,
    WithZero.log_exp, neg_neg]

theorem ord_mul (v : _root_.Valuation F ℤᵐ⁰) {f g : F} (hf : v f ≠ 0) (hg : v g ≠ 0) :
    ord v (f * g) = ord v f + ord v g := by
  rw [ord_def, ord_def, ord_def, map_mul, WithZero.log_mul hf hg]
  ring

/-- The ultrametric inequality in additive form. The sum must lie outside the valuation
support, where the order has its junk value. -/
theorem min_ord_le_ord_add (v : _root_.Valuation F ℤᵐ⁰) {f g : F} (h : v (f + g) ≠ 0) :
    min (ord v f) (ord v g) ≤ ord v (f + g) := by
  rcases eq_or_ne (v f) 0 with hf | hf
  · simp only [ord_def, v.map_add_of_left_eq_zero hf, hf, WithZero.log_zero, neg_zero]
    exact min_le_right _ _
  rcases eq_or_ne (v g) 0 with hg | hg
  · simp only [ord_def, v.map_add_of_right_eq_zero hg, hg, WithZero.log_zero, neg_zero]
    exact min_le_left _ _
  simpa only [ord_def, min_le_iff, neg_le_neg_iff, WithZero.log_le_log h hf,
    WithZero.log_le_log h hg] using le_max_iff.mp (v.map_add f g)

/-- The order reverses the valuation: an element of larger order has smaller valuation.  The
hypotheses exclude the valuation support, where the order has its junk value. -/
theorem ord_lt_ord_iff_valuation_gt (v : _root_.Valuation F ℤᵐ⁰) {f g : F} (hf : v f ≠ 0)
    (hg : v g ≠ 0) : ord v f < ord v g ↔ v g < v f := by
  rw [ord_def, ord_def, neg_lt_neg_iff, WithZero.log_lt_log hg hf]

end Ring

section CommRing

variable {F : Type*} [CommRing F]

end CommRing

section DivisionRing

variable {F : Type*} [DivisionRing F]

@[simp]
theorem ord_inv (v : _root_.Valuation F ℤᵐ⁰) (f : F) : ord v f⁻¹ = -ord v f := by
  simp [ord_def, map_inv₀, WithZero.log_inv]

@[simp]
theorem ord_zpow (v : _root_.Valuation F ℤᵐ⁰) (f : F) (n : ℤ) :
    ord v (f ^ n) = n * ord v f := by
  simp [ord_def, map_zpow₀, WithZero.log_zpow, mul_neg]

theorem ord_div (v : _root_.Valuation F ℤᵐ⁰) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord v (f / g) = ord v f - ord v g := by
  rw [div_eq_mul_inv, ord_mul v (v.ne_zero_iff.mpr hf) (v.ne_zero_iff.mpr (inv_ne_zero hg)),
    ord_inv, sub_eq_add_neg]

/-- The order of a quotient by an integral power. -/
theorem ord_div_zpow (v : _root_.Valuation F ℤᵐ⁰) {f t : F} (hf : f ≠ 0) (ht : t ≠ 0)
    (n : ℤ) : ord v (f / t ^ n) = ord v f - n * ord v t := by
  rw [ord_div v hf (zpow_ne_zero _ ht), ord_zpow]

/-- **A valuation that takes the value `exp (-1)` is surjective onto `ℤᵐ⁰`**: `exp (-1)` generates
the units of `ℤᵐ⁰`, and on a division ring a valuation attaining a generator is surjective. -/
theorem surjective_of_map_eq_exp_neg_one (v : _root_.Valuation F ℤᵐ⁰) {t : F}
    (ht : v t = WithZero.exp (-1)) : Function.Surjective v :=
  (MonoidWithZeroHom.ofClass v).surjective_of_mem_range_of_zpowers_eq_top ⟨t, show _ =
    ((Units.mk0 (WithZero.exp (-1)) WithZero.exp_ne_zero : ℤᵐ⁰ˣ) : ℤᵐ⁰) from ht⟩
    TauCeti.zpowers_mk0_exp_neg_one_eq_top

end DivisionRing

section Field

variable {F : Type*} [Field F]

theorem mem_valuationSubring_iff_ord_nonneg (v : _root_.Valuation F ℤᵐ⁰) {f : F} :
    f ∈ v.valuationSubring ↔ 0 ≤ ord v f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [_root_.Valuation.mem_valuationSubring_iff,
      valuation_eq_exp_neg_ord v (v.ne_zero_iff.mpr hf), ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega

theorem isUnit_iff_ord_eq_zero (v : _root_.Valuation F ℤᵐ⁰) {x : v.valuationSubring}
    (hx : (x : F) ≠ 0) : IsUnit x ↔ ord v (x : F) = 0 := by
  rw [_root_.Valuation.Integers.isUnit_iff_valuation_eq_one
      (_root_.Valuation.valuationSubring.integers v),
    Algebra.algebraMap_ofSubsemiring_apply,
    ord_eq_iff_valuation_eq_exp_neg v (v.ne_zero_iff.mpr hx),
    neg_zero, WithZero.exp_zero]

theorem mem_maximalIdeal_iff_ord_pos (v : _root_.Valuation F ℤᵐ⁰)
    {f : v.valuationSubring} (hf : (f : F) ≠ 0) :
    f ∈ IsLocalRing.maximalIdeal v.valuationSubring ↔ 0 < ord v (f : F) := by
  rw [_root_.Valuation.mem_maximalIdeal_iff, valuation_eq_exp_neg_ord v (v.ne_zero_iff.mpr hf),
    ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

end Field

end Valuation
