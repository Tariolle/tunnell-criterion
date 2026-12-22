
import TauTrack.Braiding.Cocycle
import Mathlib.Basic.Complex.Basic
import Backport.Patch.Mathlib.Algebra.Group.Prod
import Backport.Patch.Mathlib.Algebra.Ring.Equiv
import Backport.Patch.Mathlib.Algebra.Ring.Parity
import Backport.Patch.Mathlib.Order.Setoid.Basic


/-!
For `ζ⁴ = 1`, `ω(a, b, c) = ζ^{2abc}` is a 3-cocycle on `ℤ/2` and `c(a, b) = ζ^{ab}` completes it
to an abelian cocycle (`twoCocycle`, `twoBraiding`), with `R^{gg} = ζ` and `F^{ggg} = ζ²`. The four
values of `ζ` give `ℤ/2`-graded spaces (`1`), super vector spaces (`-1`) and the semion and
anti-semion (`±i`, associator `-1`). Over `ℂ`, `semion` has `R^{gg} = i`, `F^{ggg} = -1`, and its
associator is not a normalised coboundary (`semion_not_coboundary`).
-/

namespace TauTrack.Braiding


variable {K : Type*} [CommRing K]

/-- The exponent `0` or `1` of an element of `ℤ/2`, written multiplicatively. -/
abbrev ex (a : Multiplicative (ZMod 2)) : ℕ := (Multiplicative.toAdd a).val

theorem pow_eq_pow_of_mod_four {ζ : Kˣ} (hζ : ζ ^ 4 = 1) {m n : ℕ} (h : m % 4 = n % 4) :
    ζ ^ m = ζ ^ n := by
  rw [pow_eq_pow_mod m hζ, pow_eq_pow_mod n hζ, h]

/-- The 3-cocycle `ω(a, b, c) = ζ^{2abc}` on `ℤ/2`, for `ζ⁴ = 1`. -/
def twoCocycle (ζ : Kˣ) (hζ : ζ ^ 4 = 1) : Cocycle3 (Multiplicative (ZMod 2)) K where
  ω a b c := ζ ^ (2 * (ex a * ex b * ex c))
  cocycle a b c d := by
    simp only [← pow_add]
    apply pow_eq_pow_of_mod_four hζ
    revert a b c d
    decide
  normalised a c := by simp [ex]

theorem twoCocycle_ω (ζ : Kˣ) (hζ : ζ ^ 4 = 1) (a b c : Multiplicative (ZMod 2)) :
    (twoCocycle ζ hζ).ω a b c = ζ ^ (2 * (ex a * ex b * ex c)) := rfl

theorem inv_pow_two_mul {ζ : Kˣ} (hζ : ζ ^ 4 = 1) (n : ℕ) : (ζ ^ (2 * n))⁻¹ = ζ ^ (2 * n) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← pow_add, ← two_mul, ← mul_assoc, pow_mul, show 2 * 2 = 4 from rfl, hζ, one_pow]

/-- The braiding `c(a, b) = ζ^{ab}` over the associator `ζ^{2abc}` of `ℤ/2`. For `ζ = 1, -1` it
is the trivial and the super braiding; for `ζ² = -1` it is the **semion** (and, for the other
root, the anti-semion). -/
def twoBraiding (ζ : Kˣ) (hζ : ζ ^ 4 = 1) : AbelianCocycle (twoCocycle ζ hζ) where
  c a b := ζ ^ (ex a * ex b)
  hexagon_forward a b d := by
    simp only [twoCocycle_ω, ← pow_add]
    apply pow_eq_pow_of_mod_four hζ
    revert a b d
    decide
  hexagon_reverse a b d := by
    simp only [twoCocycle_ω, inv_pow_two_mul hζ, ← pow_add]
    apply pow_eq_pow_of_mod_four hζ
    revert a b d
    decide

/-- `i` as a unit of `ℂ`. -/
noncomputable def unitI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

theorem unitI_pow_four : unitI ^ 4 = 1 := Units.ext (by simp [unitI, Complex.I_pow_four])

end TauTrack.Braiding
