/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Weighted
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.SpecialFunctions.Exp.Summable
import TauCeti.Analysis.SpecialFunctions.Exp.LatticeSum
import TauCeti.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.ModularForms.Basic
import Mathlib.Algebra.BigOperators.Balance
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import Backport.Patch.Mathlib.NumberTheory.LSeries.Dirichlet
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.QExpansion
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic


/-!
For `k ≥ 3` the residue-weighted Eisenstein series `∑_x W(x mod N) (x₀ z + x₁)^(-k)` of
`TauCeti.NumberTheory.ModularForms.EisensteinSeries.Weighted` converges absolutely. In weight two
it does not, and the residue-class series `G₂^{a}(z) = ∑_{x ≡ a mod N} (x₀ z + x₁)⁻²` are only
conditionally convergent; like Mathlib's level-one `EisensteinSeries.G2` they fail to be modular.
Their differences with `N⁻² G₂` are modular, and are values of the Weierstrass function: pairing
each `x ≡ a` with the multiple `x - ã` of `N`, formally

`N² G₂^{a}(z) - G₂(z) = ℘((a₀ z + a₁) / N; ℤ z + ℤ)`,

where the right side is an absolutely convergent lattice sum. Accordingly, for a weight
`W : (Fin 2 → ZMod N) → ℂ` we define

`G₂^W(z) = N⁻² ∑_a W(a) ℘((a₀ z + a₁) / N; ℤ z + ℤ)`

(`TauCeti.EisensteinSeries.weightedG2`), with `a₀, a₁` the least nonnegative representatives. It
is the series `∑_y ∑_a W(a) ((ã - N y)₀ z + (ã - N y)₁)⁻²` regularized by subtracting the total
mass `∑_a W(a)` times `N⁻² G₂` (`TauCeti.EisensteinSeries.hasSum_weightedG2`); when `W` has total
mass zero, as for the weights of Eisenstein series with a nontrivial character, no regularization
occurs (`TauCeti.EisensteinSeries.hasSum_weightedG2_of_sum_eq_zero`).

As in weight `k ≥ 3`, slashing by `γ ∈ SL(2, ℤ)` replaces the weight by `a ↦ W (a γ⁻¹)`
(`TauCeti.EisensteinSeries.weightedG2_slash_apply`): the lattice of `γ z` is `(c z + d)⁻¹` times
that of `z`, and `℘` is periodic, so it only sees the division point modulo the lattice. Hence
`G₂^W` is a modular form of weight two and level `Γ(N)`
(`TauCeti.EisensteinSeries.weightedG2MF`). Holomorphy follows from the absolute convergence of the
lattice sum, locally uniformly in `z`. Boundedness at `i∞` sums the lattice series along its rows,
each of which decays like `e^(-2π |Im|)`.

By dominated convergence along the same rows, `G₂^W` tends at `i∞` to
`∑_{n ∈ ℤ} W(0, n) n⁻² - N⁻² (∑_a W(a)) · 2 ζ(2)`: the sum of the row `x₀ = 0` of the formal series,
as in weight `k ≥ 3`, minus the regularization, `2 ζ(2)` being the value at `i∞` of Mathlib's
`EisensteinSeries.G2` (`TauCeti.EisensteinSeries.tendsto_weightedG2_atImInfty`). Together with the
slash action this gives the value at `i∞` of every `SL(2, ℤ)`-translate, hence the constant terms
of `G₂^W` at all cusps.

The rows `∑_{d ∈ ℤ} W(c, d) (c z + d)⁻²` of the formal series decay exponentially in `|c|`, since
grouped by the residue of `d` they are values of `P(w) = ∑_n (w + n)⁻²` at points with imaginary
part `c Im z / N`. Their sum is `G₂^W` plus the regularization `N⁻² (∑_a W(a)) G₂`
(`TauCeti.EisensteinSeries.tsum_weightedG2Row`), where `G₂` is summed along the same rows. This is
how `G₂^W` is compared with series built from Mathlib's `EisensteinSeries.G2`.

* `TauCeti.EisensteinSeries.weightedG2`: the weight-two series weighted by `W`.
* `TauCeti.EisensteinSeries.weightedG2MF`: it is a modular form of weight two and level `Γ(N)`.
* `TauCeti.EisensteinSeries.weightedG2MFₗ`: the same, as a linear map in the weight.
* `TauCeti.EisensteinSeries.weightedG2ₗ`: the series as a linear map to functions on `ℍ`.
* `TauCeti.EisensteinSeries.weightedG2Row`: the row `∑_d W(c, d) (c z + d)⁻²` of the series.

* `TauCeti.EisensteinSeries.hasSum_weightedG2`: the series over integer pairs.
* `TauCeti.EisensteinSeries.hasSum_weightedG2_of_sum_eq_zero`: for a weight of total mass zero,
  the weighted series itself.
* `TauCeti.EisensteinSeries.weightedG2_slash_apply`: the slash action, and
  `TauCeti.EisensteinSeries.weightedG2_single_slash` for a single residue.
* `TauCeti.EisensteinSeries.weightedG2_comp_neg`: the series is unchanged when the residues are
  negated.
* `TauCeti.EisensteinSeries.mdifferentiable_weierstrassP_periodPair_div`: the division values
  `z ↦ ℘((b₀ z + b₁) / N; ℤ z + ℤ)` are holomorphic on `ℍ`.
* `TauCeti.EisensteinSeries.weightedG2_mdifferentiable`: holomorphy on `ℍ`.
* `TauCeti.EisensteinSeries.isBoundedAtImInfty_weightedG2_slash`: every `SL(2, ℤ)`-translate is
  bounded at `i∞`.
* `TauCeti.EisensteinSeries.tendsto_weightedG2_atImInfty`,
  `TauCeti.EisensteinSeries.valueAtInfty_weightedG2`: the limit at `i∞`.
* `TauCeti.EisensteinSeries.valueAtInfty_weightedG2_slash`: the value at `i∞` of every
  `SL(2, ℤ)`-translate.
* `TauCeti.EisensteinSeries.weightedG2_eq_zero_of_forall_vecMul_eq`: an `SL(2, ℤ)`-invariant
  weight has the zero series, by Mathlib's `ModularForm.levelOne_weight_two_rank_zero`.
* `TauCeti.EisensteinSeries.weightedG2_comp_castHom`: for `M ∣ N`, the series of `W` modulo `M`
  and of `c ↦ W(c mod M)` modulo `N` agree.
* `TauCeti.EisensteinSeries.weightedG2_single_eq_of_val_eq`: if `c = g e` with `N = g M`, the
  series of the single residues `c` modulo `N` and `e` modulo `M` agree up to `g²`, both being
  values of `℘` at the same division point.
* `TauCeti.EisensteinSeries.weightedG2_eq_sum_single`: the series as a combination of
  single-residue series.
* `TauCeti.EisensteinSeries.summable_weightedG2Row`: the rows form a summable family.
* `TauCeti.EisensteinSeries.hasSum_weightedG2Row`: for a weight of total mass zero, `G₂^W` is the
  sum of its rows.
* `TauCeti.EisensteinSeries.tsum_weightedG2Row`: for every weight, the rows sum to
  `G₂^W + N⁻² (∑_a W(a)) G₂`.

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §4.6, where
  the weight-two Eisenstein series of level `N` are constructed by Hecke's trick instead.
* The locally uniform convergence follows Mathlib's
  `EisensteinSeries.eisensteinSeries_tendstoLocallyUniformly` (Chris Birkbeck and David Loeffler),
  with the summands bounded by Mathlib's `PeriodPair.weierstrassP_bound`.
-/

public section

noncomputable section

open ModularForm UpperHalfPlane Matrix CongruenceSubgroup Complex Filter Set PeriodPair
open EisensteinSeries
open TauCeti.UpperHalfPlane (rowSum hasSum_rowSum summable_one_div_add_intCast_sq norm_rowSum_le_of_le_abs_im)

open scoped BigOperators MatrixGroups Topology Manifold Real

namespace TauCeti.EisensteinSeries

variable {N : ℕ} [NeZero N]

/-- The weight-two Eisenstein series weighted by `W : (Fin 2 → ZMod N) → ℂ`:
`N⁻² ∑_a W(a) ℘((a₀ z + a₁) / N; ℤ z + ℤ)`, with `a₀, a₁` the least nonnegative representatives
of the residues. -/
def weightedG2 (W : (Fin 2 → ZMod N) → ℂ) (z : ℍ) : ℂ :=
  ((N : ℂ) ^ 2)⁻¹ * ∑ a, W a * ℘[z.periodPair] (((a 0).val * (z : ℂ) + (a 1).val) / N)

lemma weightedG2_def (W : (Fin 2 → ZMod N) → ℂ) (z : ℍ) :
    weightedG2 W z =
      ((N : ℂ) ^ 2)⁻¹ * ∑ a, W a * ℘[z.periodPair] (((a 0).val * (z : ℂ) + (a 1).val) / N) :=
  (rfl)

/-- The series is linear in the weight: scalar multiples. -/
lemma weightedG2_smul (c : ℂ) (W : (Fin 2 → ZMod N) → ℂ) :
    weightedG2 (c • W) = c • weightedG2 W := by
  ext z
  simp [weightedG2, Finset.mul_sum, mul_assoc, mul_left_comm]

/-! ### The division values of `℘` -/

/-- The least nonnegative representatives of a residue pair. -/
private def lift (a : Fin 2 → ZMod N) : Fin 2 → ℤ := fun i ↦ ((a i).val : ℤ)

omit [NeZero N] in
private lemma lift_eq (a : Fin 2 → ZMod N) : lift a = fun i ↦ ((a i).val : ℤ) := (rfl)

private lemma intCast_comp_lift (a : Fin 2 → ZMod N) : ((↑) : ℤ → ZMod N) ∘ lift a = a := by
  ext i
  simp [lift]

/-- The division point of `ℤ z + ℤ` attached to an integer pair `b`. -/
private def divisionPoint (N : ℕ) (b : Fin 2 → ℤ) (z : ℍ) : ℂ := ((b 0 : ℂ) * z + b 1) / N

private lemma divisionPoint_lift (a : Fin 2 → ZMod N) (z : ℍ) :
    divisionPoint N (lift a) z = ((a 0).val * (z : ℂ) + (a 1).val) / N := by
  simp [divisionPoint, lift]

/-- `℘` only sees the division point modulo the lattice: the value at the division point of `b`
depends only on `b` modulo `N`. -/
private lemma weierstrassP_divisionPoint_eq (b : Fin 2 → ℤ) (z : ℍ) :
    ℘[z.periodPair] (divisionPoint N b z) =
      ℘[z.periodPair] (divisionPoint N (lift (((↑) : ℤ → ZMod N) ∘ b)) z) := by
  have hdvd (i : Fin 2) : (N : ℤ) ∣ b i - lift (((↑) : ℤ → ZMod N) ∘ b) i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [lift]
  obtain ⟨m, hm⟩ := hdvd 0
  obtain ⟨n, hn⟩ := hdvd 1
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h : divisionPoint N b z =
      divisionPoint N (lift (((↑) : ℤ → ZMod N) ∘ b)) z + ((m : ℂ) * z + n) := by
    have hm' : (b 0 : ℂ) = lift (((↑) : ℤ → ZMod N) ∘ b) 0 + N * m := by
      rw [← sub_eq_iff_eq_add']
      exact_mod_cast hm
    have hn' : (b 1 : ℂ) = lift (((↑) : ℤ → ZMod N) ∘ b) 1 + N * n := by
      rw [← sub_eq_iff_eq_add']
      exact_mod_cast hn
    simp only [divisionPoint]
    rw [hm', hn']
    field_simp
    ring
  rw [h]
  exact z.periodPair.weierstrassP_add_coe _
    ⟨_, intCast_mul_add_intCast_mem_lattice_periodPair z m n⟩

/-- The summands of the lattice series at a division point, as Eisenstein summands. -/
private lemma one_div_divisionPoint_sub_sq (b y : Fin 2 → ℤ) (z : ℍ) :
    1 / (divisionPoint N b z - (y 0 * z + y 1)) ^ 2 =
      (N : ℂ) ^ 2 * eisSummand 2 (b - N • y) z := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [divisionPoint, eisSummand, TauCeti.UpperHalfPlane.intCast_sub_nsmul_mul_add_intCast,
    _root_.zpow_neg, zpow_ofNat, mul_pow, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 hN), one_mul, one_div]

private lemma one_div_sq_eq_eisSummand (y : Fin 2 → ℤ) (z : ℍ) :
    1 / ((y 0 : ℂ) * z + y 1) ^ 2 = eisSummand 2 y z := by
  rw [eisSummand, _root_.zpow_neg, zpow_ofNat, one_div]

/-- The lattice series at a division point, in Eisenstein summands. -/
private lemma hasSum_weierstrassP_divisionPoint (b : Fin 2 → ℤ) (z : ℍ) :
    HasSum (fun y : Fin 2 → ℤ ↦ (N : ℂ) ^ 2 * eisSummand 2 (b - N • y) z - eisSummand 2 y z)
      (℘[z.periodPair] (divisionPoint N b z)) := by
  simpa only [one_div_divisionPoint_sub_sq, one_div_sq_eq_eisSummand] using
    hasSum_weierstrassP_periodPair z (divisionPoint N b z)

/-- **The weighted weight-two series over integer pairs.** For `ã` the least nonnegative
representatives of `a`,
`G₂^W(z) = ∑_y ∑_a W(a) (((ã - N y)₀ z + (ã - N y)₁)⁻² - N⁻² (y₀ z + y₁)⁻²)`, the series over `y`
converging absolutely. -/
theorem hasSum_weightedG2 (W : (Fin 2 → ZMod N) → ℂ) (z : ℍ) :
    HasSum (fun y : Fin 2 → ℤ ↦ ∑ a, W a *
        (eisSummand 2 ((fun i ↦ ((a i).val : ℤ)) - N • y) z - ((N : ℂ) ^ 2)⁻¹ * eisSummand 2 y z))
      (weightedG2 W z) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [weightedG2, Finset.mul_sum]
  refine hasSum_sum fun a _ ↦ ?_
  have h := ((hasSum_weierstrassP_divisionPoint (N := N) (lift a) z).mul_left (W a)).mul_left
    ((N : ℂ) ^ 2)⁻¹
  rw [divisionPoint_lift] at h
  refine h.congr_fun fun y ↦ ?_
  rw [lift_eq]
  field_simp

/-- **A weight of total mass zero needs no regularization**:
`G₂^W(z) = ∑_y ∑_a W(a) ((ã - N y)₀ z + (ã - N y)₁)⁻²`. -/
theorem hasSum_weightedG2_of_sum_eq_zero {W : (Fin 2 → ZMod N) → ℂ} (hW : ∑ a, W a = 0)
    (z : ℍ) :
    HasSum (fun y : Fin 2 → ℤ ↦ ∑ a, W a * eisSummand 2 ((fun i ↦ ((a i).val : ℤ)) - N • y) z)
      (weightedG2 W z) := by
  refine (hasSum_weightedG2 W z).congr_fun fun y ↦ ?_
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hW, zero_mul, sub_zero]

/-! ### The slash action -/

omit [NeZero N] in
/-- The division point of `b` at `γ z` is that of `b γ` at `z`, divided by `c z + d`. -/
private lemma divisionPoint_smul (γ : SL(2, ℤ)) (b : Fin 2 → ℤ) (z : ℍ) :
    divisionPoint N b (γ • z) =
      divisionPoint N (b ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) z / denom γ z := by
  rw [divisionPoint, intCast_mul_smul_add_intCast, divisionPoint, div_right_comm]

/-- The slash action on one division value. -/
private lemma weierstrassP_divisionPoint_smul (γ : SL(2, ℤ)) (a : Fin 2 → ZMod N) (z : ℍ) :
    ℘[(γ • z).periodPair] (divisionPoint N (lift a) (γ • z)) = denom γ z ^ 2 *
      ℘[z.periodPair] (divisionPoint N
        (lift (a ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))) z) := by
  rw [divisionPoint_smul, weierstrassP_periodPair_smul, weierstrassP_divisionPoint_eq,
    intCast_comp_vecMul, intCast_comp_lift]

/-- **The slash action on a weighted weight-two series.** Slashing by `γ ∈ SL(2, ℤ)` replaces the
weight `W` by `a ↦ W (a γ⁻¹)`. -/
theorem weightedG2_slash_apply (W : (Fin 2 → ZMod N) → ℂ) (γ : SL(2, ℤ)) :
    weightedG2 W ∣[(2 : ℤ)] γ = weightedG2 (fun a ↦
      W (a ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))) := by
  ext z
  have hD := denom_ne_zero γ z
  simp_rw [SL_slash_apply, weightedG2, ← divisionPoint_lift, weierstrassP_divisionPoint_smul]
  have hsum : ∑ a, W a * (denom γ z ^ 2 * ℘[z.periodPair] (divisionPoint N
        (lift (a ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))) z)) =
      denom γ z ^ 2 * ∑ a, W (a ᵥ* (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod N)) :
        Matrix (Fin 2) (Fin 2) (ZMod N))) * ℘[z.periodPair] (divisionPoint N (lift a) z) := by
    rw [Finset.mul_sum]
    -- reindex the residues by `a ↦ a γ`
    have h₂ : ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) *
        (((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one,
        Matrix.SpecialLinearGroup.coe_one]
    refine Eq.trans (Finset.sum_congr rfl fun a _ ↦ ?_)
      (Matrix.SpecialLinearGroup.sum_comp_vecMul _ (γ : SL(2, ZMod N)))
    simp only [Matrix.vecMul_vecMul, h₂, Matrix.vecMul_one]
    ring
  rw [hsum, _root_.zpow_neg, zpow_ofNat]
  field_simp

/-! ### Holomorphy -/

/-- The lattice series at a division point converges locally uniformly in `z`. -/
private lemma tendstoLocallyUniformly_weierstrassP_divisionPoint (b : Fin 2 → ℤ) :
    TendstoLocallyUniformly
      (fun (s : Finset (Fin 2 → ℤ)) (z : ℍ) ↦
        ∑ y ∈ s, ((N : ℂ) ^ 2 * eisSummand 2 (b - N • y) z - eisSummand 2 y z))
      (fun z : ℍ ↦ ℘[z.periodPair] (divisionPoint N b z)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, B, hB, HABK⟩ := subset_verticalStrip_of_isCompact hK
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun z : ℍ ↦ (z : ℂ))
    continuous_coe.continuousOn
  set r₀ := r ⟨⟨A, B⟩, hB⟩
  have hr₀ : 0 < r₀ := r_pos _
  set R : ℝ := ‖(b 0 : ℂ)‖ * |M| + ‖(b 1 : ℂ)‖ + 1
  have hR : 0 < R := by positivity
  have hlim : (fun z : ℍ ↦ ℘[z.periodPair] (divisionPoint N b z)) =
      fun z ↦ ∑' y, ((N : ℂ) ^ 2 * eisSummand 2 (b - N • y) z - eisSummand 2 y z) :=
    funext fun z ↦ (hasSum_weierstrassP_divisionPoint b z).tsum_eq.symm
  rw [hlim]
  refine tendstoUniformlyOn_tsum_of_cofinite_eventually
    (u := fun y ↦ 10 * R * r₀ ^ (-3 : ℝ) * ‖y‖ ^ (-3 : ℝ))
    ((summable_one_div_norm_rpow (by norm_num)).mul_left _) ?_
  have hev : ∀ᶠ y : Fin 2 → ℤ in cofinite, 2 * R / r₀ ≤ ‖y‖ := by
    rw [← cocompact_eq_cofinite]
    exact tendsto_norm_cocompact_atTop.eventually_ge_atTop _
  filter_upwards [hev] with y hy z hz
  have hy' : 2 * R ≤ r₀ * ‖y‖ := by
    rwa [div_le_iff₀' hr₀] at hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp only [norm_zero, mul_zero] at hy'
    linarith
  -- the summand in the coordinates of the lattice
  rw [← one_div_divisionPoint_sub_sq, ← one_div_sq_eq_eisSummand]
  have hl : r₀ * ‖y‖ ≤ ‖(y 0 : ℂ) * z + y 1‖ :=
    (mul_le_mul_of_nonneg_right (r_lower_bound_on_verticalStrip z hB (HABK hz))
      (norm_nonneg _)).trans (r_mul_max_le z hy0)
  have hx : ‖divisionPoint N b z‖ < R :=
    (Complex.norm_mul_add_div_natCast_le N (b 0) (b 1) ((hM z hz).trans (le_abs_self M))).trans_lt
      (lt_add_one _)
  refine (weierstrassP_bound R hR _ hx _ (hy'.trans hl)).trans ?_
  rw [mul_assoc (10 * R), ← Real.mul_rpow hr₀.le (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) hl (by norm_num)) (by positivity)

omit [NeZero N] in
/-- **The division values of `℘` are holomorphic**: for `b ∈ ℤ²`, the function
`z ↦ ℘((b₀ z + b₁) / N; ℤ z + ℤ)` is holomorphic on `ℍ`. -/
theorem mdifferentiable_weierstrassP_periodPair_div (b : Fin 2 → ℤ) :
    MDiff fun z : ℍ ↦ ℘[z.periodPair] (((b 0 : ℂ) * z + b 1) / N) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simpa [PeriodPair.weierstrassP_zero] using mdifferentiable_const
  have : NeZero N := ⟨hN⟩
  exact TauCeti.UpperHalfPlane.mdifferentiable_of_tendstoLocallyUniformly
    (tendstoLocallyUniformly_weierstrassP_divisionPoint b) (Eventually.of_forall fun _ ↦
      UpperHalfPlane.mdifferentiable_iff.mpr (DifferentiableOn.fun_sum fun y _ ↦
        ((eisSummand_extension_differentiableOn 2 _).const_mul _).sub
          (eisSummand_extension_differentiableOn 2 y)))

/-- **The weighted weight-two series is holomorphic on `ℍ`.** -/
theorem weightedG2_mdifferentiable (W : (Fin 2 → ZMod N) → ℂ) : MDiff (weightedG2 W) := by
  have h (a : Fin 2 → ZMod N) := mdifferentiable_weierstrassP_periodPair_div (N := N) (lift a)
  simp only [lift_eq, Int.cast_natCast] at h
  have hsum : MDiff fun z : ℍ ↦ ∑ a, W a *
      ℘[z.periodPair] (((a 0).val * (z : ℂ) + (a 1).val) / N) := by
    convert MDifferentiable.sum (t := Finset.univ)
      (f := fun a (z : ℍ) ↦ W a * ℘[z.periodPair] (((a 0).val * (z : ℂ) + (a 1).val) / N))
      fun a _ ↦ mdifferentiable_const.mul (h a) using 1
    ext z
    simp [Finset.sum_apply]
  rw [show weightedG2 W = _ from funext (weightedG2_def W)]
  exact mdifferentiable_const.mul hsum

/-! ### Boundedness at infinity -/

/-- The decay constant of the rows with `|Im w| ≥ 1 / N`. -/
private def rowConst (N : ℕ) : ℝ := 4 * π ^ 2 / (1 - Real.exp (-2 * π * (1 / N))) ^ 2

private lemma rowConst_nonneg (N : ℕ) : 0 ≤ rowConst N := by
  unfold rowConst
  positivity

/-- The row bound in the form used along the lattice: `e^(-2π |Im w|) ≤ e^(-2π (|m| - 1))`. -/
private lemma norm_rowSum_le_of_le (w : ℂ) {m : ℤ} (hw : 1 / (N : ℝ) ≤ |w.im|)
    (hm : |(m : ℝ)| - 1 ≤ |w.im|) :
    ‖rowSum w‖ ≤ rowConst N * Real.exp (-2 * π * (|(m : ℝ)| - 1)) := by
  have hN : (0 : ℝ) < 1 / N := one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hK := rowConst_nonneg N
  rw [rowConst] at hK ⊢
  exact (norm_rowSum_le_of_le_abs_im hN hw).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) hK)

omit [NeZero N] in
/-- The imaginary part of `m z` is `|m| Im z` in absolute value. -/
private lemma abs_im_intCast_mul (m : ℤ) (z : ℍ) : |((m : ℂ) * z).im| = |(m : ℝ)| * z.im := by
  simp [abs_mul, abs_of_pos z.im_pos]

/-- The rows `P(m z)`, `m ≠ 0`, of the lattice series, on `1 ≤ Im z`. -/
private lemma norm_rowSum_intCast_mul_le {m : ℤ} (hm : m ≠ 0) {z : ℍ} (hz : 1 ≤ z.im) :
    ‖rowSum (m * z)‖ ≤ rowConst N * Real.exp (-2 * π * (|(m : ℝ)| - 1)) := by
  have hN1 : (1 : ℝ) / N ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast NeZero.one_le) (Nat.cast_nonneg N)
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have ht : |(m : ℝ)| ≤ |((m : ℂ) * z).im| := by
    rw [abs_im_intCast_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) hz
  exact norm_rowSum_le_of_le _ (by linarith) (by linarith)

omit [NeZero N] in
/-- The imaginary part of `x - m z` at a division point `x = (a₀ z + a₁) / N` is
`(a₀ / N - m) Im z`. -/
private lemma im_divisionPoint_sub (a : Fin 2 → ZMod N) (m : ℤ) (z : ℍ) :
    (divisionPoint N (lift a) z - m * z).im = (((a 0).val : ℝ) / N - m) * z.im := by
  simp only [divisionPoint, lift, Complex.sub_im, Complex.div_natCast_im, Complex.add_im,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Int.cast_natCast,
    Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero, UpperHalfPlane.coe_im]
  ring

/-- For `(m, a₀) ≠ (0, 0)`, the coefficient `a₀ / N - m` of `Im z` in the imaginary part of
`x - m z` is at least `1 / N` in absolute value, as `a₀ - N m` is a nonzero integer. -/
private lemma one_div_le_abs_val_div_sub (a : Fin 2 → ZMod N) {m : ℤ}
    (h0 : ¬(m = 0 ∧ (a 0).val = 0)) : 1 / (N : ℝ) ≤ |((a 0).val : ℝ) / N - m| := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hk : (1 : ℝ) ≤ |((a 0).val : ℝ) - N * m| := by
    have hk' : ((a 0).val : ℤ) - N * m ≠ 0 := by
      intro h
      have hlt : ((a 0).val : ℤ) < N := by exact_mod_cast ZMod.val_lt (a 0)
      rcases lt_trichotomy m 0 with hm | hm | hm
      · nlinarith
      · exact h0 ⟨hm, by subst hm; omega⟩
      · nlinarith
    exact_mod_cast Int.one_le_abs hk'
  have hc : |((a 0).val : ℝ) / N - m| = |((a 0).val : ℝ) - N * m| / N := by
    have : ((a 0).val : ℝ) / N - m = (((a 0).val : ℝ) - N * m) / N := by
      field_simp
    rw [this, abs_div, abs_of_pos hN]
  rw [hc]
  gcongr

/-- The rows `P(x - m z)` at a division point `x = (a₀ z + a₁) / N`, for `(m, a₀) ≠ (0, 0)`, on
`1 ≤ Im z`: the imaginary part of `x - m z` is `(a₀ / N - m) Im z` with `a₀ - N m` a nonzero
integer. -/
private lemma norm_rowSum_divisionPoint_sub_le (a : Fin 2 → ZMod N) {m : ℤ}
    (h0 : ¬(m = 0 ∧ (a 0).val = 0)) {z : ℍ} (hz : 1 ≤ z.im) :
    ‖rowSum (divisionPoint N (lift a) z - m * z)‖ ≤
      rowConst N * Real.exp (-2 * π * (|(m : ℝ)| - 1)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set c : ℝ := ((a 0).val : ℝ) / N
  have him : (divisionPoint N (lift a) z - m * z).im = (c - m) * z.im :=
    im_divisionPoint_sub a m z
  have hc1 : 1 / (N : ℝ) ≤ |c - m| := one_div_le_abs_val_div_sub a h0
  have hc2 : |(m : ℝ)| - 1 ≤ |c - m| := by
    have h0' : c < 1 := by
      rw [div_lt_one hN]
      exact_mod_cast ZMod.val_lt (a 0)
    have h0'' : 0 ≤ c := by positivity
    have := abs_sub_abs_le_abs_sub (m : ℝ) c
    rw [abs_of_nonneg h0'', abs_sub_comm] at this
    linarith
  have ht : |c - m| ≤ |(divisionPoint N (lift a) z - m * z).im| := by
    rw [him, abs_mul, abs_of_pos z.im_pos]
    exact le_mul_of_one_le_right (abs_nonneg _) hz
  exact norm_rowSum_le_of_le _ (hc1.trans ht) (hc2.trans ht)

/-- The bounds for the rows: a summable majorant independent of `z` on `1 ≤ Im z`. -/
private def rowBound (N : ℕ) (a : Fin 2 → ZMod N) (m : ℤ) : ℝ :=
  2 * rowConst N * Real.exp (-2 * π * (|(m : ℝ)| - 1)) +
    if m = 0 then ‖rowSum ((a 1).val / N)‖ + ‖rowSum 0‖ else 0

omit [NeZero N] in
private lemma summable_rowBound (a : Fin 2 → ZMod N) : Summable (rowBound N a) := by
  refine Summable.add (Summable.mul_left _ summable_exp_neg_two_pi_mul_abs_sub_one)
    (summable_of_hasFiniteSupport ?_)
  refine (Set.finite_singleton 0).subset fun m hm ↦ ?_
  rw [Set.mem_singleton_iff]
  by_contra h
  exact hm (by simp [h])

/-- Each row of the lattice series at a division point is bounded by `rowBound` on
`1 ≤ Im z`. -/
private lemma norm_rowSum_sub_rowSum_le (a : Fin 2 → ZMod N) (m : ℤ) {z : ℍ} (hz : 1 ≤ z.im) :
    ‖rowSum (divisionPoint N (lift a) z - m * z) - rowSum (m * z)‖ ≤ rowBound N a m := by
  refine (norm_sub_le _ _).trans ?_
  have hK := rowConst_nonneg N
  have h₂ : ‖rowSum (m * z)‖ ≤ rowConst N * Real.exp (-2 * π * (|(m : ℝ)| - 1)) +
      if m = 0 then ‖rowSum 0‖ else 0 := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp only [↓reduceIte, Int.cast_zero, zero_mul]
      exact le_add_of_nonneg_left (by positivity)
    simpa only [hm, ↓reduceIte, add_zero] using norm_rowSum_intCast_mul_le hm hz
  have h₁ : ‖rowSum (divisionPoint N (lift a) z - m * z)‖ ≤
      rowConst N * Real.exp (-2 * π * (|(m : ℝ)| - 1)) +
        if m = 0 then ‖rowSum ((a 1).val / N)‖ else 0 := by
    by_cases h0 : m = 0 ∧ (a 0).val = 0
    · obtain ⟨rfl, ha⟩ := h0
      have : divisionPoint N (lift a) z - ((0 : ℤ) : ℂ) * z = (a 1).val / N := by
        simp [divisionPoint, lift, ha]
      simp only [this, ↓reduceIte]
      exact le_add_of_nonneg_left (by positivity)
    refine le_add_of_le_of_nonneg (norm_rowSum_divisionPoint_sub_le a h0 hz) ?_
    split_ifs <;> positivity
  calc _ ≤ _ := add_le_add h₁ h₂
    _ = rowBound N a m := by
      simp only [rowBound]
      split_ifs <;> ring

/-- Each division value of `℘` is bounded on `1 ≤ Im z`, by summing the lattice series along its
rows. -/
private lemma norm_weierstrassP_divisionPoint_le (a : Fin 2 → ZMod N) {z : ℍ} (hz : 1 ≤ z.im) :
    ‖℘[z.periodPair] (divisionPoint N (lift a) z)‖ ≤ ∑' m, rowBound N a m :=
  (hasSum_weierstrassP_periodPair_rows z _).norm_le_of_bounded (summable_rowBound a).hasSum
    fun m ↦ norm_rowSum_sub_rowSum_le a m hz

/-- **The weighted weight-two series is bounded at `i∞`.** -/
theorem isBoundedAtImInfty_weightedG2 (W : (Fin 2 → ZMod N) → ℂ) :
    IsBoundedAtImInfty (weightedG2 W) := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  refine ⟨‖((N : ℂ) ^ 2)⁻¹‖ * ∑ a, ‖W a‖ * ∑' m, rowBound N a m, 1, fun z hz ↦ ?_⟩
  rw [weightedG2, norm_mul]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [norm_mul, ← divisionPoint_lift]
  gcongr
  exact norm_weierstrassP_divisionPoint_le a hz

/-- Every `SL(2, ℤ)`-translate of the weighted weight-two series is bounded at `i∞`. -/
theorem isBoundedAtImInfty_weightedG2_slash (W : (Fin 2 → ZMod N) → ℂ) (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty (weightedG2 W ∣[(2 : ℤ)] γ) := by
  rw [weightedG2_slash_apply]
  exact isBoundedAtImInfty_weightedG2 _

/-! ### The value at infinity -/

/-! ### The modular form -/

/-- The weighted weight-two series as a slash invariant form of level `Γ(N)`: an element of
`Γ(N)` reduces to the identity modulo `N`, so it does not change the weight. -/
def weightedG2SIF (W : (Fin 2 → ZMod N) → ℂ) : SlashInvariantForm Γ(N) 2 where
  toFun := weightedG2 W
  slash_action_eq' A hA := by
    obtain ⟨A, (hA : A ∈ Γ(N)), rfl⟩ := hA
    simp [SpecialLinearGroup.mapGL, ← SL_slash, weightedG2_slash_apply,
      Gamma_mem'.mp (inv_mem hA)]

/-- **The weighted weight-two series is a modular form** of weight two and level `Γ(N)`. -/
def weightedG2MF (W : (Fin 2 → ZMod N) → ℂ) : ModularForm Γ(N) 2 where
  toSlashInvariantForm := weightedG2SIF W
  holo' := weightedG2_mdifferentiable W
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    exact fun γ _ ↦ isBoundedAtImInfty_weightedG2_slash W γ

@[simp]
lemma coe_weightedG2MF (W : (Fin 2 → ZMod N) → ℂ) : ⇑(weightedG2MF W) = weightedG2 W := (rfl)

/-! ### Weights invariant under `SL(2, ℤ)` -/

/-! ### Changing the level -/

variable {M : ℕ} [NeZero M]

/-! ### Common division points -/

/-! ### The series along rows -/

/-- The row `c` of the weight-two series weighted by `W`: `∑_{d ∈ ℤ} W(c, d) (c z + d)⁻²`. -/
def weightedG2Row (W : (Fin 2 → ZMod N) → ℂ) (z : ℍ) (c : ℤ) : ℂ :=
  ∑' d : ℤ, W ((↑) ∘ ![c, d]) * eisSummand 2 ![c, d] z

omit [NeZero N] in
/-- The defining series of a row. -/
lemma weightedG2Row_def (W : (Fin 2 → ZMod N) → ℂ) (z : ℍ) (c : ℤ) :
    weightedG2Row W z c = ∑' d : ℤ, W ((↑) ∘ ![c, d]) * eisSummand 2 ![c, d] z :=
  (rfl)

/-- Each row converges absolutely: the terms `W(c, d) (c z + d)⁻²` of the row `c` are summable. -/
theorem summable_weightedG2Row_terms (W : (Fin 2 → ZMod N) → ℂ) (z : ℍ) (c : ℤ) :
    Summable fun d : ℤ ↦ W ((↑) ∘ ![c, d]) * eisSummand 2 ![c, d] z := by
  have h2 : Summable fun d : ℤ ↦ ‖eisSummand 2 ![c, d] z‖ :=
    summable_norm_iff.mpr <| (linear_right_summable (z : ℂ) c (k := 2) le_rfl).congr
      fun d ↦ by simp [eisSummand, _root_.zpow_neg]
  refine (h2.mul_left (∑ b, ‖W b‖)).of_norm_bounded fun d ↦ ?_
  rw [norm_mul]
  gcongr
  exact Finset.single_le_sum (f := fun b ↦ ‖W b‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)

/-- A row grouped by the residue of `d` modulo `N`:
`∑_d W(c, d) (c z + d)⁻² = N⁻² ∑_{b mod N} W(c, b) P((c z + b) / N)`. -/
private lemma weightedG2Row_eq_sum_rowSum (W : (Fin 2 → ZMod N) → ℂ) (z : ℍ) (c : ℤ) :
    weightedG2Row W z c = ((N : ℂ) ^ 2)⁻¹ *
      ∑ b : ZMod N, W ((↑) ∘ ![c, (b.val : ℤ)]) * rowSum ((c * z + b.val) / N) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine ((summable_weightedG2Row_terms W z c).hasSum.sum_zmod_val_sub N).unique ?_
  rw [Finset.mul_sum]
  refine hasSum_sum fun b _ ↦ ?_
  have h := ((Equiv.neg ℤ).hasSum_iff.mpr (hasSum_rowSum ((c * z + b.val) / N))).mul_left
    (((N : ℂ) ^ 2)⁻¹ * W ((↑) ∘ ![c, (b.val : ℤ)]))
  convert h using 1
  · ext y
    have hW : W ((↑) ∘ ![c, (b.val : ℤ) - N * y]) = W ((↑) ∘ ![c, (b.val : ℤ)]) := by
      congr 1
      ext i
      fin_cases i <;> simp
    simp only [Function.comp_apply, Equiv.neg_apply, hW, eisSummand, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_neg, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast]
    rw [_root_.zpow_neg, zpow_ofNat]
    field_simp
    ring
  · ring

/-- Away from `c = 0` the rows decay exponentially in `|c|`: the points `(c z + b) / N` have
imaginary part `c Im z / N`. -/
private lemma norm_weightedG2Row_le (W : (Fin 2 → ZMod N) → ℂ) (z : ℍ) {c : ℤ} (hc : c ≠ 0) :
    ‖weightedG2Row W z c‖ ≤ ‖((N : ℂ) ^ 2)⁻¹‖ * (N * ((∑ a, ‖W a‖) *
      (4 * π ^ 2 / (1 - Real.exp (-2 * π * (z.im / N))) ^ 2))) *
        Real.exp (-(2 * π * (z.im / N) * |(c : ℝ)|)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hτ : 0 < z.im / N := div_pos z.im_pos hN
  have him (b : ZMod N) : |(((c : ℂ) * z + b.val) / N).im| = |(c : ℝ)| * (z.im / N) := by
    have h : (((c : ℂ) * z + b.val) / N).im = c * (z.im / N) := by
      simp only [Complex.div_natCast_im, Complex.add_im, Complex.mul_im, Complex.intCast_re,
        Complex.intCast_im, Complex.natCast_im, UpperHalfPlane.coe_im, zero_mul, add_zero]
      ring
    rw [h, abs_mul, abs_of_pos hτ]
  have hrow (b : ZMod N) : ‖rowSum ((c * z + b.val) / N)‖ ≤
      4 * π ^ 2 / (1 - Real.exp (-2 * π * (z.im / N))) ^ 2 *
        Real.exp (-(2 * π * (z.im / N) * |(c : ℝ)|)) := by
    have h1 : z.im / N ≤ |(((c : ℂ) * z + b.val) / N).im| := by
      rw [him]
      exact le_mul_of_one_le_left hτ.le (by exact_mod_cast Int.one_le_abs hc)
    refine (norm_rowSum_le_of_le_abs_im hτ h1).trans (le_of_eq ?_)
    rw [him]
    ring_nf
  rw [weightedG2Row_eq_sum_rowSum, norm_mul, mul_assoc]
  gcongr
  refine (norm_sum_le _ _).trans ?_
  calc ∑ b : ZMod N, ‖W ((↑) ∘ ![c, (b.val : ℤ)]) * rowSum ((c * z + b.val) / N)‖
      ≤ ∑ _b : ZMod N, (∑ a, ‖W a‖) * (4 * π ^ 2 / (1 - Real.exp (-2 * π * (z.im / N))) ^ 2 *
          Real.exp (-(2 * π * (z.im / N) * |(c : ℝ)|))) := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        rw [norm_mul]
        gcongr
        · exact Finset.single_le_sum (f := fun a ↦ ‖W a‖) (fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ _)
        · exact hrow b
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        ring

/-- **The rows of a weighted weight-two series are summable**, for every weight: away from
`c = 0` they decay like `e^(-2π |c| Im z / N)`. -/
theorem summable_weightedG2Row (W : (Fin 2 → ZMod N) → ℂ) (z : ℍ) :
    Summable (weightedG2Row W z) := by
  have hτ : 0 < 2 * π * (z.im / N) := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    positivity
  refine ((summable_exp_neg_mul_abs_int hτ).mul_left (‖((N : ℂ) ^ 2)⁻¹‖ * (N * ((∑ a, ‖W a‖) *
    (4 * π ^ 2 / (1 - Real.exp (-2 * π * (z.im / N))) ^ 2))))).of_norm_bounded_eventually ?_
  filter_upwards [eventually_cofinite_ne 0] with c hc
  exact norm_weightedG2Row_le W z hc

/-- **A weighted weight-two series of total mass zero along rows**:
`G₂^W(z) = ∑_{c ∈ ℤ} ∑_{d ∈ ℤ} W(c, d) (c z + d)⁻²`, the rows forming a summable family. -/
theorem hasSum_weightedG2Row {W : (Fin 2 → ZMod N) → ℂ} (hW : ∑ a, W a = 0) (z : ℍ) :
    HasSum (weightedG2Row W z) (weightedG2 W z) := by
  have hR := summable_weightedG2Row W z
  -- the sums over the boxes, grouped by the first coordinate, are finite sums of rows
  have hbox := hasSum_weightedG2_of_sum_eq_zero hW z
  rw [← (finTwoArrowEquiv ℤ).symm.hasSum_iff] at hbox
  have hfib : HasSum (fun y : ℤ ↦ ∑ a : ZMod N, weightedG2Row W z ((a.val : ℤ) - N * y))
      (weightedG2 W z) := by
    refine hbox.prod_fiberwise fun y₀ ↦ ?_
    refine (hasSum_sum fun a₀ _ ↦
      (summable_weightedG2Row_terms W z _).hasSum.sum_zmod_val_sub N).congr_fun fun y₁ ↦ ?_
    rw [Function.comp_apply, ← (finTwoArrowEquiv (ZMod N)).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₀ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
    have hfun : (fun i ↦ (((finTwoArrowEquiv (ZMod N)).symm (a₀, a₁) i).val : ℤ)) -
        N • (finTwoArrowEquiv ℤ).symm (y₀, y₁) =
          ![(a₀.val : ℤ) - N * y₀, (a₁.val : ℤ) - N * y₁] := by
      ext i
      fin_cases i <;> simp
    have hW' : W ((finTwoArrowEquiv (ZMod N)).symm (a₀, a₁)) =
        W ((↑) ∘ ![(a₀.val : ℤ) - N * y₀, (a₁.val : ℤ) - N * y₁]) := by
      congr 1
      ext i
      fin_cases i <;> simp
    rw [hfun, hW']
  exact (hR.hasSum.sum_zmod_val_sub N).unique hfib ▸ hR.hasSum

end TauCeti.EisensteinSeries
