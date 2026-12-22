/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
public import TauCeti.FieldTheory.FunctionField.Differential.LocalComponent


/-!
The divisor `(ω)` of a nonzero Weil differential of an algebraic function field `F / k` with exact
constant field is the greatest divisor `D` with `ω ∈ Ω_F(D)`, a condition on *all* the places at
once.  Its coefficient `v_P (ω)` at a single place is nevertheless determined by the local
component `ω_P` alone:

`v_P (ω) = max {m : ℤ | ω_P z = 0 whenever v_P z ≤ exp m}`.

That the maximum is attained by `v_P (ω)` is the bound `ω ∈ Ω_F ((ω))` read at `P`; that nothing
larger belongs to the set is the maximality of `(ω)`, applied to the divisor obtained from `(ω)`
by resetting its coefficient at `P` to `m` — the other coefficients are unchanged, so the
local-component criterion for membership in `Ω_F` needs only the hypothesis at `P`.

This is the half of Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed.,
Proposition 1.7.3(a) that mentions the divisor `(ω)`; the other half, that `ω_P` never vanishes
identically, is in `TauCeti.FieldTheory.FunctionField.Differential.LocalNonvanishing`.

At a **rational** place the characterization sharpens to a single value: writing `r = v_P (ω)`,
some function with a pole of order at most `r + 1` at `P` is not killed by `ω_P`, and subtracting
a constant multiple of `t ^ (-r - 1)` from it — possible because the residue field is `k` — lands
in the part `ω_P` does kill.  So `ω_P` is already nonzero on the single power `t ^ (-r - 1)` of
any uniformizer `t`.  This is what pins down the normalization of the canonical Weil differential
of the rational function field.

* `TauCeti.isGreatest_weilDifferentialOrder` and `TauCeti.le_weilDifferentialOrder_iff`: the order
  `v_P (ω)` is the largest bound the local component `ω_P` respects (Stichtenoth,
  Proposition 1.7.3(a)).
* `TauCeti.repartitionDualComponent_uniformizer_zpow_ne_zero`: at a rational place, `ω_P` is
  nonzero on `t ^ (-v_P (ω) - 1)` for every uniformizer `t`.

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 1.7.3(a).
-/

public section

namespace TauCeti

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **The order of a nonzero Weil differential at a place is determined by its local component
there** (Stichtenoth, Proposition 1.7.3(a)): `v_P (ω)` is the greatest `m` for which `ω_P` kills
every function whose pole at `P` is bounded by `m`. -/
theorem isGreatest_weilDifferentialOrder (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0) (P : Place k F) :
    IsGreatest {m : ℤ | ∀ z : F, P.valuation z ≤ WithZero.exp m →
        repartitionDualComponent ω P z = 0} (weilDifferentialOrder hF hex hmem hω P) := by
  have hW := isGreatest_weilDifferentialDivisor hF hex hmem hω
  constructor
  · intro z hz
    exact repartitionDualComponent_apply_eq_zero_of_le hW.1 P
      (by rwa [coeff_weilDifferentialDivisor])
  · intro m hm
    -- Reset the coefficient of `(ω)` at `P` to `m`; the local-component criterion then shows that
    -- `ω` is still bounded by the modified divisor, which maximality of `(ω)` sends back to `P`.
    set W := weilDifferentialDivisor hF hex hmem hω
    set D : Divisor k F := W + (m - W.coeff P) • WeilDivisor.ofPoint P with hDdef
    have hDP : D.coeff P = m := by
      rw [hDdef, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_self, mul_one]
      ring
    have hDQ : ∀ Q : Place k F, Q ≠ P → D.coeff Q = W.coeff Q := fun Q hQ ↦ by
      rw [hDdef, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero, add_zero]
    have hmemD : ω ∈ weilDifferentialFiltration D := by
      rw [mem_weilDifferentialFiltration_iff_repartitionDualComponent_eq_zero hmem]
      intro Q z hz
      rcases eq_or_ne Q P with rfl | hQ
      · exact hm z (hDP ▸ hz)
      · exact repartitionDualComponent_apply_eq_zero_of_le hW.1 Q (by rwa [hDQ Q hQ] at hz)
    have hle := WeilDivisor.coeff_le_coeff (hW.2 hmemD) P
    rw [hDP] at hle
    rwa [← coeff_weilDifferentialDivisor hF hex hmem hω]

/-- **The order of a nonzero Weil differential, as a bound on its local component** (Stichtenoth,
Proposition 1.7.3(a)): `m ≤ v_P (ω)` exactly when `ω_P` kills every function whose pole at `P` is
bounded by `m`. -/
theorem le_weilDifferentialOrder_iff (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hmem : ω ∈ weilDifferentialSpace k F) (hω : ω ≠ 0) (P : Place k F) (m : ℤ) :
    m ≤ weilDifferentialOrder hF hex hmem hω P ↔
      ∀ z : F, P.valuation z ≤ WithZero.exp m → repartitionDualComponent ω P z = 0 := by
  refine ⟨fun hm z hz ↦ (isGreatest_weilDifferentialOrder hF hex hmem hω P).1 z
    (hz.trans (WithZero.exp_le_exp.mpr hm)),
    fun hm ↦ (isGreatest_weilDifferentialOrder hF hex hmem hω P).2 hm⟩

end TauCeti
