
import TauTrack.S56.EulerCoeff
import TauTrack.S56.RungEuler


/-!
`S56/EulerCoeff.lean` matches the library's `L`-function of `E32Q : y² = x³ − x` with the
coefficients of `η(4z)²η(8z)²` at the primes (`LFunction_E32Q_prime_eq_coeff`). Here the match is
extended to every `n`, as `modularity_27a3` does for `y² + y = x³` (`BSD27Two.lean`).

Both sides are multiplicative and satisfy the same recursion at each prime:

* the curve side by the Euler factors of `EulerCoeff.lean` (`LFunction_E32Q_prime_pow_add_two`,
  `LFunction_E32Q_two_pow`);
* the form side by the first rung of the ladder at `i`: `rung4 1 n = 2·c(n)` (`rung4_one`), with
  `rung4_mul_coprime` (`RungMultiplicative.lean`) and `rung4_split_pow`, `rung4_inert_even`,
  `rung4_inert_odd`, `rung4_two_pow` (`RungEuler.lean`).

* `eta32AF`: the coefficients of `η(4z)²η(8z)²` as an arithmetic function;
* `hecke32_mul`, `hecke32_prime_pow`, `eta32AF_isMultiplicative`: the Hecke relations, from the
  lattice;
* `modularity_32a`: **`E32Q.LFunction n = [qⁿ] η(4z)²η(8z)²` for every `n`**, with no input.

No modular form enters the proof: the form side is unique factorisation in `ℤ[i]`. The theorem
is classical (Deuring's theorem for CM curves; the form is Hecke's theta series of the Grössen-
character of `ℚ(i)`). S75, task T2.1 (`docs/ZETA-TATE-CONSOLIDATION.md`).
-/

open PowerSeries

namespace TauTrack.S56

open TauTrack.S54

theorem coeff_eta32Series_zero : coeff 0 eta32Series = 0 :=
  coeff_eta32Series_of_mod_four (n := 0) (by norm_num)

/-- The coefficients of `η(4z)²η(8z)²` as an arithmetic function. -/
noncomputable def eta32AF : ArithmeticFunction ℤ :=
  ⟨fun n ↦ coeff n eta32Series, coeff_eta32Series_zero⟩

theorem eta32AF_apply (n : ℕ) : eta32AF n = coeff n eta32Series := rfl

theorem coeff_eta32Series_one : coeff 1 eta32Series = 1 := by
  have h := rung4_one 1
  rw [rung4_at_one] at h
  omega

/-- **Multiplicativity on coprime indices**, from the first rung at `i`. -/
theorem hecke32_mul {m n : ℕ} (h : m.Coprime n) :
    coeff (m * n) eta32Series = coeff m eta32Series * coeff n eta32Series := by
  have := rung4_mul_coprime 1 h
  rw [rung4_one, rung4_one, rung4_one] at this
  exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination this)

/-- **The Hecke recursion at an odd prime**: `c(p^{e+2}) = c(p)·c(p^{e+1}) − p·c(pᵉ)`. -/
theorem hecke32_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (e : ℕ) :
    coeff (p ^ (e + 2)) eta32Series =
      coeff p eta32Series * coeff (p ^ (e + 1)) eta32Series - p * coeff (p ^ e) eta32Series := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hcase : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hcase with h4 | h4
  · have := rung4_split_pow p h4 1 e
    rw [rung4_one, rung4_one, rung4_one, rung4_one, pow_one] at this
    exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination this)
  · have hp0 : coeff p eta32Series = 0 := coeff_eta32Series_of_mod_four (by omega)
    rw [hp0, zero_mul, zero_sub]
    rcases Nat.even_or_odd' e with ⟨k, rfl | rfl⟩
    · have h2 := rung4_inert_even p h4 1 (k + 1)
      have h0 := rung4_inert_even p h4 1 k
      rw [rung4_one, mul_one] at h2 h0
      rw [show 2 * k + 2 = 2 * (k + 1) by ring]
      have e2 : coeff (p ^ (2 * (k + 1))) eta32Series = (-(p : ℤ)) ^ (k + 1) := by omega
      have e0 : coeff (p ^ (2 * k)) eta32Series = (-(p : ℤ)) ^ k := by omega
      rw [e2, e0]
      ring
    · have h2 := rung4_inert_odd h4 1 (k + 1)
      have h0 := rung4_inert_odd h4 1 k
      rw [rung4_one] at h2 h0
      rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring]
      have e2 : coeff (p ^ (2 * (k + 1) + 1)) eta32Series = 0 := by omega
      have e0 : coeff (p ^ (2 * k + 1)) eta32Series = 0 := by omega
      rw [e2, e0]
      ring

theorem eta32AF_isMultiplicative : eta32AF.IsMultiplicative :=
  ⟨coeff_eta32Series_one, fun {_ _} h ↦ hecke32_mul h⟩

/-- **Modularity of 32a2 in the coefficient form of TauCeti's statement**:
`E32Q.LFunction n = [qⁿ] η(4z)²η(8z)²` for every `n`. -/
theorem modularity_32a (n : ℕ) : E32Q.LFunction n = coeff n eta32Series := by
  have key : E32Q.LFunction = eta32AF := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
      E32Q.isMultiplicative_LFunction _ eta32AF_isMultiplicative]
    intro p i hp
    have : Fact p.Prime := ⟨hp⟩
    by_cases h2 : p = 2
    · subst h2
      cases i with
      | zero => rw [pow_zero, E32Q.isMultiplicative_LFunction.map_one,
          eta32AF_isMultiplicative.map_one]
      | succ e =>
        rw [LFunction_E32Q_two_pow e, eta32AF_apply]
        exact (coeff_eta32Series_of_mod_four (by rw [pow_succ]; omega)).symm
    · induction i using Nat.twoStepInduction with
      | zero => rw [pow_zero, E32Q.isMultiplicative_LFunction.map_one,
          eta32AF_isMultiplicative.map_one]
      | one => rw [pow_one, LFunction_E32Q_prime_eq_coeff p h2, eta32AF_apply]
      | more e ih0 ih1 =>
        rw [LFunction_E32Q_prime_pow_add_two p h2 e, ih0, ih1, eta32AF_apply, eta32AF_apply,
          eta32AF_apply, hecke32_prime_pow hp h2 e, frobeniusTrace_curve32_eq_coeff]
  rw [key, eta32AF_apply]

end TauTrack.S56
