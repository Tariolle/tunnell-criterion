
import TauTrack.S69.ShimuraContinuation
import TauTrack.S69.ShimuraUnfold
import TauTrack.S69.F1Form
import TauTrack.S69.EisensteinDual
import TauCeti.NumberTheory.ModularForms.Fricke.Conjugation
import TauCeti.NumberTheory.ModularForms.Fricke.Operator


/-!
S69 stage 5(d), second layer (`docs/S69-RANKIN-SELBERG-P.md`).

`L_RS(t) = Σ rsCoeff(n) n^{−t}` (`RankinL`) has the Euler product

  `L_RS(t) = ∏_{p ≥ 5} S_p(p^{−t})^{−1}`,   `Re t > 7/2`   (`hasProd_rsLocal`),

where `S_p(T) = 1 − e₁T + e₂T² − e₃T³ + e₄T⁴ = ∏_{i,j}(1 − αᵢβⱼT)` is the Satake polynomial of
`f₁ ⊗ f₂` at `p` (`satake_product`), built from `aₚ`, `χ₁₂(p)p`, `bₚ`, `χ₋₃(p)p²`. The factors at
`2` and `3` are `1`.

* `aₙ b̄ₙ = aₙ bₙ` with `aₙ = coeffA n`, `bₙ = coeffB n` for every `n` (`abCoeff_eq`): `b` is real,
  `aₙ = 0` unless `n ≡ 1, 5 (12)`, and `bₙ` is the Hecke theta coefficient for `n` prime to 6;
  hence `aₙ b̄ₙ` is multiplicative (`abCoeff_mul`) and vanishes at `2^e`, `3^e`, `e ≥ 1`.
* Mathlib's Euler products for `L(η, 2t − 3)` and for the multiplicative `aₙ b̄ₙ n^{−t}`.
* The formal identity `S_p(T) · Σ aₚₑbₚₑ Tᵉ = 1 − χ₋₄(p)p³T²` (`rankin_local_P`, stage 1(a)) is
  evaluated at `T = p^{−t}` (`hasSum_coeff_mul_mk`, `satakeP_mul_tsum`): Cauchy products with a
  polynomial are finite shifts.
* The factor `(1 − η(p)p^{3−2t})^{−1}` of `L(η, 2t − 3)` cancels the right side.
-/

open Complex Finset
open UpperHalfPlane hiding I
open CongruenceSubgroup ModularGroup TauCeti TauCeti.ModularForm LSeries
open scoped Real ComplexConjugate MatrixGroups ModularForm LSeries.notation

namespace TauTrack.S69.RankinEuler

open TauTrack TauTrack.S69 ShimuraInputs F1Form

/-! ### The coefficients `aₙ b̄ₙ` -/

/-! ### `η` at primes -/

/-! ### Evaluating a polynomial times a power series -/

/-- `Σ coeffₙ((Σⱼ aⱼXʲ) · Σ cₖXᵏ) xⁿ = (Σⱼ aⱼxʲ) Σ cₖxᵏ` when `Σ cₖxᵏ` converges. -/
theorem hasSum_coeff_mul_mk (a : ℕ → ℂ) (J : ℕ) (c : ℕ → ℂ) (x : ℂ)
    (hS : Summable fun k ↦ c k * x ^ k) :
    HasSum (fun n ↦ PowerSeries.coeff n ((∑ j ∈ range J, PowerSeries.C (a j) * PowerSeries.X ^ j) *
        PowerSeries.mk c) * x ^ n)
      ((∑ j ∈ range J, a j * x ^ j) * ∑' k, c k * x ^ k) := by
  have hshift : ∀ j, HasSum (fun n ↦ (if j ≤ n then c (n - j) else 0) * x ^ n)
      (x ^ j * ∑' k, c k * x ^ k) := by
    intro j
    have h := hS.hasSum.mul_left (x ^ j)
    have hsupp : ∀ n ∉ Set.range (fun k : ℕ ↦ k + j),
        (fun n ↦ (if j ≤ n then c (n - j) else 0) * x ^ n) n = 0 := by
      intro n hn
      have : n < j := by
        by_contra h'
        exact hn ⟨n - j, Nat.sub_add_cancel (by omega)⟩
      simp [show ¬ j ≤ n by omega]
    refine ((add_left_injective j).hasSum_iff hsupp).mp ?_
    convert h using 1
    funext k
    simp only [Function.comp_apply, le_add_iff_nonneg_left, zero_le, ↓reduceIte,
      Nat.add_sub_cancel, pow_add]
    ring
  have hsum := hasSum_sum (s := range J) fun j _ ↦ (hshift j).mul_left (a j)
  convert hsum using 1
  · funext n
    simp only [Finset.sum_mul, map_sum, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

theorem hasSum_one_sub_C_mul_X_sq (k x : ℂ) :
    HasSum (fun n ↦ PowerSeries.coeff n (1 - PowerSeries.C k * PowerSeries.X ^ 2 : PowerSeries ℂ) *
      x ^ n) (1 - k * x ^ 2) := by
  have h : ∀ n ∉ range 3, PowerSeries.coeff n (1 - PowerSeries.C k * PowerSeries.X ^ 2 :
      PowerSeries ℂ) * x ^ n = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    simp [PowerSeries.coeff_one, show n ≠ 0 by omega,
      show n ≠ 2 by omega]
  have h2 : HasSum (fun n ↦ PowerSeries.coeff n (1 - PowerSeries.C k * PowerSeries.X ^ 2 :
      PowerSeries ℂ) * x ^ n) (∑ n ∈ range 3, PowerSeries.coeff n (1 - PowerSeries.C k *
        PowerSeries.X ^ 2 : PowerSeries ℂ) * x ^ n) :=
    hasSum_sum_of_ne_finset_zero h
  have e : ∑ n ∈ range 3, PowerSeries.coeff n (1 - PowerSeries.C k * PowerSeries.X ^ 2 :
      PowerSeries ℂ) * x ^ n = 1 - k * x ^ 2 := by
    simp [Finset.sum_range_succ, PowerSeries.coeff_one]
    ring
  rwa [e] at h2

/-! ### The Satake polynomial -/

/-! ### The Euler product -/

end TauTrack.S69.RankinEuler
