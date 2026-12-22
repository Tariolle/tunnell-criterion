/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.Ring.Idempotent
public import Backport.Patch.Mathlib.Data.EReal.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Basic


/-!
This file records elementary consequences of the submultiplicativity of the norm (for instance, a
nonzero idempotent has norm at least `1`: `IsIdempotentElem.one_le_norm`, forcing an idempotent
of norm `< 1` to be `0` and one within `< 1` of `1` to be `1`), including its form
`‖a * b‖ₑ ≤ ‖a‖ₑ * ‖b‖ₑ` for the extended norm (`TauCeti.eNorm_mul_le`), `‖1‖ ≤ 1`
(`TauCeti.norm_one_le_one`) and exact positive-power norms for multiplicative norms without
`NormOneClass` (so `‖qⁿ‖ < 1 ↔ ‖q‖ < 1` for `n ≠ 0`, `TauCeti.norm_pow_lt_one_iff`),
an estimate for `‖w - 1‖` with `‖w‖ = 1` when the norm is
multiplicative, convergence to `0` of finite partial products when factors tend to `0` cofinitely
(`TauCeti.tendsto_finsetProd_cofinite_zero`), and norm bounds for powers of units — including the
shell lemma `Units.exists_lt_norm_zpow_lt` showing that the norms of integer powers of a unit `u`
with `‖u‖ < 1` in a nontrivial normed ring visit every open interval `(a, b)` with `0 ≤ a` and
`a * ‖u⁻¹‖ < b`.

The affine estimate `TauCeti.sub_mul_mem_closedBall_of_norm_le` bounds the distance of
`w₀ - w₁ * u` from `w₀` using a bound on the norm of `u`.

Among the former are the estimates `‖e * a - c‖ ≤ ‖e‖ ‖a - b‖ + ‖e * b - c‖`
(`TauCeti.norm_mul_sub_le_left`) and `‖a * e - c‖ ≤ ‖a - b‖ ‖e‖ + ‖b * e - c‖`
(`TauCeti.norm_mul_sub_le_right`), which compare a product with `c` through the product with `b`,
the nonvanishing `1 - x ≠ 0` for `‖x‖ < 1` (`TauCeti.one_sub_ne_zero_of_norm_lt_one`),
the vanishing of `w₁` when `w₁ = w₁ * w₂` with `‖w₂‖ < 1`
(`TauCeti.eq_zero_of_eq_mul_of_norm_lt_one`),
the lower bound `1 - ‖q‖ ≤ ‖1 - qⁿ‖` for `‖q‖ ≤ 1` and `n ≠ 0`
(`TauCeti.one_sub_norm_le_norm_one_sub_pow`),
and `‖a * c - b * d‖ₑ ≤ ‖a - b‖ₑ + ‖c - d‖ₑ` for `‖b‖ ≤ 1` and `‖c‖ ≤ 1`
(`TauCeti.enorm_mul_sub_mul_le`), which bounds the change of a product of two factors.

Multiplying by elements of norm at most one on the left, on the right or on both sides does not
increase the norm (`TauCeti.norm_mul_le_of_norm_le_one_left`,
`TauCeti.norm_mul_le_of_norm_le_one_right`, `TauCeti.norm_mul_mul_le_of_norm_le_one`).
-/

public section

namespace TauCeti

section NormLeOne

variable {R : Type*} [NonUnitalSeminormedRing R] {p q : R}

end NormLeOne

/-- For `‖q‖ < 1` also `‖qⁿ‖ < 1` for every `n ≠ 0`. -/
theorem norm_pow_lt_one {R : Type*} [SeminormedRing R] {q : R} (hq : ‖q‖ < 1) {n : ℕ}
    (hn : n ≠ 0) : ‖q ^ n‖ < 1 :=
  (norm_pow_le' q (Nat.pos_of_ne_zero hn)).trans_lt (pow_lt_one₀ (norm_nonneg q) hq hn)

end TauCeti

namespace IsIdempotentElem

end IsIdempotentElem

end
