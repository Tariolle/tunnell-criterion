
import TauTrack.S56.KunnethTrace
import TauCeti.AlgebraicGeometry.EllipticCurve.CharacterSum


/-!
The `ℚ(ζ₁₂)` table (`docs/ZETA12-GALOIS-TABLE.md`) has four rows `1, χ₋₄, χ₋₃, χ₁₂`. Twisting a
curve by a quadratic character `χ_d` multiplies its Frobenius traces by `χ_d(p)`. For the two CM
curves the twist by the curve's own character changes nothing, because the trace vanishes at the
inert primes. So the four twists of each curve fall into two classes:

* `E_i : y² = x³ − x` (32a2): the twists by `1` and `χ₋₄` have the traces of `E_i`; the twists by
  `χ₋₃` and `χ₁₂` have the traces of `y² = x³ − 9x` (conductor 288).
* `E_ρ : y² + y = x³` (27a3), that is `y² = x³ + 16`: the twists by `1` and `χ₋₃` have the traces of
  `E_ρ`; the twists by `χ₋₄` and `χ₁₂` have the traces of `y² = x³ − 16`, and also of
  `y² = x³ + 432` (conductor 432).

* `frobeniusTrace_shortW_twist`: **`a_q(y² = x³ + ad²x + bd³) = χ(d)·a_q(y² = x³ + ax + b)`** over
  every finite field of odd characteristic, by `x ↦ dx` in the character sum.
* `frobeniusTrace_curve27_eq_shortRho`: `y² + y = x³` and `y² = x³ + 16` have the same trace at
  every odd `p`.
* `frobeniusTrace_twist288_eq` (`χ(3)` and `χ(−3)`), `frobeniusTrace_twist432_eq` (`χ(−1)`),
  `frobeniusTrace_twist432b_eq` (`χ(3)`), `frobeniusTrace_twistFermat_eq` (`χ(−3)`): the twists as
  curves; `frobeniusTrace_twistFermat_eq_curve27`: the Fermat cubic `y² = x³ − 432` has the traces
  of `E_ρ`.
* `quadraticChar_neg_one_mul_frobeniusTrace_curve32`, `quadraticChar_neg_three_mul_frobeniusTrace_curve27`:
  **the twist by the curve's own CM character is invisible**: `χ₋₄(p)a_p(E_i) = a_p(E_i)` and
  `χ₋₃(p)a_p(E_ρ) = a_p(E_ρ)`.
* `twist_rows_curve32`, `twist_rows_curve27`: the four rows collapse to two trace sequences per curve.
* `quadraticChar_neg_one_eq`, `quadraticChar_neg_three_eq`, `quadraticChar_three_eq`: the rows are
  stated with the Legendre symbols `(−1/p)`, `(−3/p)`, `(3/p)`; these lemmas identify them with the
  Dirichlet characters `χ₋₄`, `χ₋₃`, `χ₁₂` as functions of `p mod 4, 3, 12` (quadratic reciprocity for
  `−1`, `−3`, `3`; the converse for `−3` by a cube root of unity `(s − 1)/2`).

Ranks: `Rank432.lean` (`y² = x³ − 16` has rank 0); `y² = x³ − 9x` in `Rank288.lean`.

Credits: quadratic twists (Hecke; Shimura); the vanishing at inert primes is Deuring's. ZETA12 BSD
lead.
-/

open WeierstrassCurve Polynomial

namespace TauTrack.Zeta12

open TauTrack.S54 TauTrack.S56

section ShortWeierstrass

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The short Weierstrass curve `y² = x³ + ax + b`. -/
def shortW (a b : F) : WeierstrassCurve F := ⟨0, 0, 0, a, b⟩

instance (a b : F) : (shortW a b).IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem frobeniusTrace_shortW (hF : ringChar F ≠ 2) (a b : F) :
    (shortW a b).frobeniusTrace = -∑ x : F, quadraticChar F (x ^ 3 + a * x + b) := by
  rw [frobeniusTrace_eq_neg_sum_quadraticChar_of_isCharNeTwoNF _ hF]
  simp [shortW]

/-- **Twisting moves the character sum by `χ(d)`**: substitute `x = du`. -/
theorem sum_quadraticChar_twist (a b d : F) (hd : d ≠ 0) :
    ∑ x : F, quadraticChar F (x ^ 3 + a * d ^ 2 * x + b * d ^ 3) =
      quadraticChar F d * ∑ x : F, quadraticChar F (x ^ 3 + a * x + b) := by
  rw [← Fintype.sum_equiv (Equiv.mulLeft₀ d hd)
    (fun u ↦ quadraticChar F ((d * u) ^ 3 + a * d ^ 2 * (d * u) + b * d ^ 3)) _ (fun _ ↦ rfl),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have h : (d * u) ^ 3 + a * d ^ 2 * (d * u) + b * d ^ 3 = d ^ 2 * (d * (u ^ 3 + a * u + b)) := by
    ring
  rw [h, map_mul, map_mul, map_pow, quadraticChar_sq_one hd, one_mul]

/-- **The trace of a quadratic twist**: `a_q(y² = x³ + ad²x + bd³) = χ(d)·a_q(y² = x³ + ax + b)`. -/
theorem frobeniusTrace_shortW_twist (hF : ringChar F ≠ 2) (a b d : F) (hd : d ≠ 0) :
    (shortW (a * d ^ 2) (b * d ^ 3)).frobeniusTrace =
      quadraticChar F d * (shortW a b).frobeniusTrace := by
  rw [frobeniusTrace_shortW hF, frobeniusTrace_shortW hF, mul_neg, ← sum_quadraticChar_twist a b d hd]

end ShortWeierstrass

/-! ### The curves -/

variable (p : ℕ) [hp : Fact p.Prime]

theorem ringChar_zmod_ne_two (h2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; exact h2

theorem curve32_eq_shortW : curve32 (ZMod p) = shortW (-1) 0 := rfl

/-! ### The own-character twists are invisible -/

/-- `χ₋₄(p)·a_p(E_i) = a_p(E_i)`: either `−1` is a square, or the trace vanishes. -/
theorem quadraticChar_neg_one_mul_frobeniusTrace_curve32 :
    quadraticChar (ZMod p) (-1) * (curve32 (ZMod p)).frobeniusTrace =
      (curve32 (ZMod p)).frobeniusTrace := by
  by_cases h : p % 4 = 1
  · have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    rw [(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hsq, one_mul]
  · rw [frobeniusTrace_curve32_inert p h, mul_zero]

/-! ### The Legendre symbols are the Dirichlet characters `χ₋₄`, `χ₋₃`, `χ₁₂` -/

/-! ### Two trace sequences per curve -/

/-! ### The Fermat cubic -/
