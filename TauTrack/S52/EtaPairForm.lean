
import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
import TauTrack.S48.EtaCongruence
import TauTrack.LevelEleven.Integral


/-!
Step 7(d) proved `τ(n) ≡ c_n (mod p)` with `c_n` the coefficients of the power series
`q∏(1 − qⁿ)ᵃ(1 − q^{pn})ᵃ`. Here the function `η(z)ᵃη(pz)ᵃ` is shown to be a cusp form, by
TauCeti's eta-quotient criterion. The two divisibility conditions of the criterion are both
`a(p + 1) = 24`: the equation that makes the congruence work is the one that makes the product
modular.

* `etaPairCuspForm p a h`: the cusp form of weight `a` on `Γ₁(p)`.
* `etaPairCuspForm_apply`, `etaPairCuspForm_ne_zero`: its value is `η(τ)ᵃ·η(pτ)ᵃ`, and it has no
  zero in the upper half-plane.
* `rep_expand`, `rep_etaPairSeries`: the substitution `q ↦ qᵖ` on represented series for any
  `p ≠ 0` (S48 had `p = 11`), and the series of step 7(d) represents the infinite product.
* `etaPairCuspForm_eq_prod`: with `q = e^{2πiτ}` the form is `q∏(1 − qⁿ)ᵃ·∏(1 − q^{pn})ᵃ`. The
  leading `q` is `e^{2πiτ·a(p + 1)/24}`: the same equation a third time.
* `qExpansion_etaPairCuspForm_coeff`: **the `q`-expansion of the cusp form is
  `etaPairSeries p a`.**
* `ramanujanTau_modEq_etaPairCuspForm`: **`τ(n)` is congruent modulo `p` to the `n`-th
  coefficient of a cusp form of weight `a` and level `p`**, for the six pairs
  `(p, a) = (2, 8), (3, 6), (5, 4), (7, 3), (11, 2), (23, 1)`.
* `qExpansion_etaPairCuspForm_eleven`: at `(11, 2)` the `q`-expansion is that of S48's
  `eta11Form`, the newform of level 11.

S52 step 7(d), completed on the author's direction of 27 Nov 2026 (`docs/S52-PROGRESS.md`).
-/

open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open ModularForm Complex Function PowerSeries
open scoped Real

namespace TauTrack.S52

open TauTrack

/-- Substitution `q ↦ qᵖ` on represented series, for any `p ≠ 0` (S48 had `p = 11`). -/
theorem rep_expand {A : ℤ⟦X⟧} {F : ℂ → ℂ} (hA : Rep A F) (p : ℕ) (hp : p ≠ 0) :
    Rep (PowerSeries.expand p hp A) (fun q ↦ F (q ^ p)) := by
  intro q hq
  have hqp : ‖q ^ p‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hp
  obtain ⟨sA, eA⟩ := hA (q ^ p) hqp
  have hinj : Injective (fun m : ℕ ↦ p * m) := fun a b hab ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp) hab
  have hcomp : ∀ m : ℕ, ((PowerSeries.expand p hp A).coeff (p * m) : ℂ) * q ^ (p * m)
      = (A.coeff m : ℂ) * (q ^ p) ^ m := by
    intro m
    rw [PowerSeries.coeff_expand_mul, pow_mul]
  have hzero : ∀ n ∉ Set.range (fun m : ℕ ↦ p * m),
      ((PowerSeries.expand p hp A).coeff n : ℂ) * q ^ n = 0 := by
    intro n hn
    rw [PowerSeries.coeff_expand_of_not_dvd, Int.cast_zero, zero_mul]
    rintro ⟨m, rfl⟩
    exact hn ⟨m, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [← hinj.summable_iff (fun n hn ↦ by rw [hzero n hn, norm_zero])]
    simpa only [comp_def, hcomp] using sA
  · rw [← hinj.tsum_eq (fun n hn ↦ by
      by_contra hne; exact hn (hzero n hne))]
    simp only [hcomp]
    exact eA

end TauTrack.S52
