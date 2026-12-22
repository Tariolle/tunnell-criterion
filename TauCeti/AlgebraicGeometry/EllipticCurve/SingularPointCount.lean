/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.NodePolynomial
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Basic
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite


/-!
The projective equation points of a Weierstrass model split into its nonsingular affine points,
its singular affine points, and the point at infinity. Mathlib's `WeierstrassCurve.Affine.Point`
contains the first and third parts. Consequently, `pointCount` is the cardinality of that point
type plus the number of rational singular points whenever the affine equation has finitely many
rational solutions. The base field itself need not be finite for these comparisons.

Over a field a Weierstrass model has at most one singular point. Thus a rational singular point
contributes exactly one to `pointCount`; the theorem `pointCount_eq_card_point_add_one_iff`
characterises this case.

Over a finite field of `q` elements the singular point is rational and the count is explicit. Move
the singular point to the origin, where the equation reads `y² + a₁ x y = x³ + a₂ x²`. Away from
the origin a solution has `x ≠ 0`, and its slope `t = y / x` determines it: `x = t² + a₁ t − a₂`,
and `t` is not a root of the tangent quadratic `T² + a₁ T − a₂`. So the model has `q + 2 − r`
points, where `r` counts the rational tangent slopes, and its Frobenius trace `q + 1 − pointCount`
is `r − 1`. The node polynomial is `c₄` times the tangent quadratic, and the discriminant of that
quadratic squares to `c₄`. The three shapes of singularity therefore give the three classical
local invariants: `1` at a split node, `−1` at a nonsplit node and `0` at a cusp.

* `WeierstrassCurve.pointCount_eq_card_point_add_card_singular`: the projective equation count is
  the nonsingular point count plus the number of singular affine points.
* `WeierstrassCurve.pointCount_eq_card_point_add_one_of_isSingular`: a given rational singular
  point contributes exactly one.
* `WeierstrassCurve.pointCount_eq_card_point_add_one_iff`: adding one is equivalent to the
  existence of a rational singular point.
* `WeierstrassCurve.frobeniusTrace_eq_one_of_splits`,
  `WeierstrassCurve.frobeniusTrace_eq_neg_one_of_not_splits` and
  `WeierstrassCurve.frobeniusTrace_eq_zero_of_c₄_eq_zero`: over a finite field, the trace of a
  singular model is `1` at a split node, `−1` at a nonsplit node and `0` at a cusp.

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1, III.2.5, V.1.
-/

public section

namespace TauCeti

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

section Trace

open Polynomial

/-- The tangent quadratic `T² + a₁ T - a₂` of a model singular at the origin, whose roots are the
slopes of the tangent lines there. -/
private noncomputable abbrev tangentQuadratic : F[X] :=
  C 1 * X ^ 2 + C W.a₁ * X + C (-W.a₂)

/-- **The solutions at a model singular at the origin are parametrised by the tangent slope.**
Away from the origin a solution `(x, y)` has `x ≠ 0`, and its slope `t = y / x` satisfies
`x = t² + a₁ t - a₂`; conversely every `t` off the roots of the tangent quadratic gives the solution
`(t² + a₁ t - a₂, t (t² + a₁ t - a₂))`. So the solutions and the roots together number `q + 1`. -/
private theorem card_equation_add_card_rootSet_of_isSingular_zero [Finite F]
    (h : W.toAffine.IsSingular 0 0) :
    Nat.card {p : F × F // W.toAffine.Equation p.1 p.2} +
      Nat.card ((tangentQuadratic W).rootSet F) = Nat.card F + 1 := by
  classical
  have hE := WeierstrassCurve.Affine.equation_iff_of_isSingular_zero h
  set S := {p : F × F // W.toAffine.Equation p.1 p.2}
  -- the only solution with `x = 0` is the origin
  have hx : ∀ p : S, p.val.1 = 0 → p.val = 0 := by
    rintro ⟨⟨x, y⟩, hp⟩ (rfl : x = 0)
    have : y ^ 2 = 0 := by simpa using (hE 0 y).1 hp
    simp [pow_eq_zero_iff two_ne_zero |>.1 this]
  have hslope : ∀ {x y : F}, x ≠ 0 → W.toAffine.Equation x y →
      (y / x) ^ 2 + W.a₁ * (y / x) - W.a₂ = x := fun hx0 hp ↦ by
    field_simp
    linear_combination (hE _ _).1 hp
  let e : {p : S // p.val.1 ≠ 0} ≃ {t : F // ¬ t ^ 2 + W.a₁ * t - W.a₂ = 0} :=
    { toFun p := ⟨p.val.val.2 / p.val.val.1, by rw [hslope p.property p.val.property]; exact
        p.property⟩
      invFun t := ⟨⟨(t.val ^ 2 + W.a₁ * t.val - W.a₂, t.val * (t.val ^ 2 + W.a₁ * t.val - W.a₂)),
        (hE _ _).2 (by ring)⟩, t.property⟩
      left_inv := by
        rintro ⟨⟨⟨x, y⟩, hp⟩, hx0⟩
        ext <;> simp only [hslope hx0 hp]
        field_simp
      right_inv := by
        rintro ⟨t, ht⟩
        exact Subtype.ext (mul_div_cancel_right₀ t ht) }
  have hroot : Nat.card ((tangentQuadratic W).rootSet F) =
      Nat.card {t : F // t ^ 2 + W.a₁ * t - W.a₂ = 0} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun t ↦ ?_)
    have h0 : tangentQuadratic W ≠ 0 := fun h0 ↦ by
      simpa using congrArg (fun p : F[X] ↦ p.coeff 2) h0
    rw [mem_rootSet, and_iff_right h0]
    simp [sub_eq_add_neg]
  have h1 : Nat.card {p : S // p.val.1 = 0} = 1 :=
    Nat.card_eq_one_iff_exists.2 ⟨⟨⟨0, (hE 0 0).2 (by ring)⟩, rfl⟩,
      fun p ↦ Subtype.ext (Subtype.ext (hx p.val p.property))⟩
  rw [hroot, ← Nat.card_congr (Equiv.sumCompl fun p : S ↦ p.val.1 = 0), Nat.card_sum, h1,
    Nat.card_congr e, ← Nat.card_congr (Equiv.sumCompl fun t : F ↦ t ^ 2 + W.a₁ * t - W.a₂ = 0),
    Nat.card_sum]
  omega

/-- **Moving the singular point to the origin.** Over a finite field a model with `Δ = 0` has a
rational singular point, and translating it to the origin changes neither the trace, nor `c₄`, nor
whether the node polynomial splits. -/
private theorem exists_isSingular_zero_frobeniusTrace_eq [Finite F] (hΔ : W.Δ = 0) :
    ∃ V : WeierstrassCurve F, V.toAffine.IsSingular 0 0 ∧
      W.frobeniusTrace = Nat.card ((tangentQuadratic V).rootSet F) - 1 ∧
      V.c₄ = W.c₄ ∧ (V.nodePolynomial.Splits ↔ W.nodePolynomial.Splits) := by
  obtain ⟨x, y, h⟩ := WeierstrassCurve.Affine.exists_isSingular_of_Δ_eq_zero W.toAffine hΔ
  set C : WeierstrassCurve.VariableChange F := ⟨1, x, 0, y⟩
  have h₀ : (C • W).toAffine.IsSingular 0 0 :=
    (WeierstrassCurve.Affine.isSingular_iff_variableChange _ x y).1 h
  refine ⟨C • W, h₀, ?_, ?_, ?_⟩
  · have := congrArg (Nat.cast : ℕ → ℤ)
      (card_equation_add_card_rootSet_of_isSingular_zero (C • W) h₀)
    push_cast at this
    rw [← WeierstrassCurve.variableChange_frobeniusTrace W C, WeierstrassCurve.frobeniusTrace_def,
      WeierstrassCurve.pointCount_def]
    push_cast
    linarith
  · exact WeierstrassCurve.variableChange_translate_c₄ W x y
  · simpa using WeierstrassCurve.splits_variableChange_nodePolynomial_map_iff (RingHom.id F) W C

/-- **The Frobenius trace at a cusp is `0`.** A singular model over a finite field with `c₄ = 0`
has one tangent slope at its singular point, and `q` nonsingular points, the point at infinity
included. -/
theorem _root_.WeierstrassCurve.frobeniusTrace_eq_zero_of_c₄_eq_zero [Finite F] (hΔ : W.Δ = 0)
    (hc₄ : W.c₄ = 0) : W.frobeniusTrace = 0 := by
  obtain ⟨V, h, htr, hc, -⟩ := exists_isSingular_zero_frobeniusTrace_eq W hΔ
  have hb := WeierstrassCurve.Affine.c₄_eq_b₂_sq_of_isSingular_zero h
  have hd0 : discrim 1 V.a₁ (-V.a₂) = 0 := by
    simpa [discrim, WeierstrassCurve.b₂] using
      (pow_eq_zero_iff two_ne_zero).1 (hb ▸ hc.trans hc₄)
  rw [htr, Nat.card_eq_fintype_card, card_rootSet_quadratic_of_discrim_eq_zero one_ne_zero
    (splits_quadratic_of_discrim_eq_zero hd0) hd0]
  norm_num

/-- **The Frobenius trace at a split node is `1`.** A singular model over a finite field with
`c₄ ≠ 0` whose node polynomial splits has two rational tangent slopes at its node, and `q - 1`
nonsingular points, the point at infinity included. -/
theorem _root_.WeierstrassCurve.frobeniusTrace_eq_one_of_splits [Finite F] (hΔ : W.Δ = 0)
    (hc₄ : W.c₄ ≠ 0) (hs : W.nodePolynomial.Splits) : W.frobeniusTrace = 1 := by
  obtain ⟨V, h, htr, hc, hsV⟩ := exists_isSingular_zero_frobeniusTrace_eq W hΔ
  rw [← hsV, V.nodePolynomial_eq_of_isSingular_zero h,
    splits_mul_iff_right (C_ne_zero.2 (hc ▸ hc₄)) (Splits.C _)] at hs
  have hsep : (tangentQuadratic V).Separable := by
    rw [separable_quadratic_iff_discrim_ne_zero one_ne_zero]
    have hb₂ : V.b₂ ≠ 0 := fun h0 ↦ hc₄ (by
      rw [← hc, WeierstrassCurve.Affine.c₄_eq_b₂_sq_of_isSingular_zero h, h0]
      simp)
    simpa [discrim, WeierstrassCurve.b₂] using hb₂
  rw [htr, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree hsep (by rwa [Algebra.algebraMap_self, map_id]),
    natDegree_quadratic one_ne_zero]
  norm_num

/-- **The Frobenius trace at a nonsplit node is `-1`.** A singular model over a finite field whose
node polynomial does not split has no rational tangent slope at its node, and `q + 1`
nonsingular points, the point at infinity included. -/
theorem _root_.WeierstrassCurve.frobeniusTrace_eq_neg_one_of_not_splits [Finite F]
    (hΔ : W.Δ = 0) (hs : ¬ W.nodePolynomial.Splits) :
    W.frobeniusTrace = -1 := by
  obtain ⟨V, h, htr, -, hsV⟩ := exists_isSingular_zero_frobeniusTrace_eq W hΔ
  rw [← hsV, V.nodePolynomial_eq_of_isSingular_zero h] at hs
  have ht : ¬ (tangentQuadratic V).Splits := fun ht ↦ hs ((Splits.C _).mul ht)
  rw [splits_quadratic_iff_exists_root one_ne_zero] at ht
  have : IsEmpty ((tangentQuadratic V).rootSet F) :=
    ⟨fun t ↦ ht ⟨t.val, by simpa [aeval_def] using (mem_rootSet.1 t.property).2⟩⟩
  rw [htr, Nat.card_of_isEmpty]
  norm_num

end Trace

end TauCeti

end
