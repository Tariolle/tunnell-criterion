module

public import TauTrack.Dedekind.BellHom
public import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic
public import Backport.Patch.Mathlib.NumberTheory.LSeries.Dirichlet


/-!
For complex `α, β` and `Re s`, `Re(s − α)`, `Re(s − β)`, `Re(s − α − β) > 1`:

  `ζ(s) ζ(s − α) ζ(s − β) ζ(s − α − β) = ζ(2s − α − β) ∑ σ_α(n) σ_β(n) n^{−s}`

(`riemannZeta_mul_eq_LSeries_sigmaC_mul`). This is formula (1.28) of Iwaniec–Kowalski, *Analytic
Number Theory*; it is stated without proof (`sorry`) in the PNT+ project
(`PrimeNumberTheoremAnd/IwaniecKowalskiCh1.lean`, `zeta_mul_zeta_mul_zeta_mul_zeta_eq`, read
17 Nov 2026). The proof here uses the Bell series homomorphism of `BellHom.lean`.

* `powC ν`: `n ↦ n^ν`; `sigmaC ν = ζ * powC ν`, so `σ_ν(n) = ∑_{d ∣ n} d^ν` (`sigmaC_apply`). At a
  prime `p`, with `a = p^ν`: the Bell series of `powC ν` is `∑ aᵏXᵏ` and
  `σ_ν(pᵏ) = 1 + a + … + aᵏ`.
* `mk_geomSum_mul`: the power series identity, for all `a, b`,

  `∑ₖ (1 + … + aᵏ)(1 + … + bᵏ) Xᵏ = (1 − abX²) / ((1 − X)(1 − aX)(1 − bX)(1 − abX))`.

  Proof without division by `a − 1`: with `Sₖ = 1 + … + aᵏ`, `Tₖ = 1 + … + bᵏ`,
  `SₖTₖ − Sₖ₋₁Tₖ₋₁ = aᵏTₖ + bᵏSₖ − (ab)ᵏ`, and `∑ aᵏTₖXᵏ = 1/((1 − aX)(1 − abX))`.
* `sqLift f`: the function `m² ↦ f(m)`, zero off the squares. It is multiplicative if `f` is, its
  L-series at `s` is that of `f` at `2s`, and for `f = μ · n^c` its Bell series at `p` is
  `1 − p^c X²`.
* `sigmaC_pmul_eq`: `σ_α · σ_β = ζ * n^α * n^β * n^{α+β} * sqLift(μ · n^{α+β})` as arithmetic
  functions: both sides are multiplicative and have the same Bell series at every prime.
* Take L-series: `sqLift(μ · n^{α+β})` has L-series `1/ζ(2s − α − β)`.
-/

@[expose] public section

open ArithmeticFunction PowerSeries

namespace TauTrack

/-- `ζ` as a complex-valued arithmetic function. -/
local notation "ζC" => ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)

/-- `μ` as a complex-valued arithmetic function. -/
local notation "μC" => ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)

/-! ## `n ↦ n^ν` and `σ_ν` -/

/-- The arithmetic function `n ↦ n^ν` (and `0 ↦ 0`). -/
noncomputable def powC (ν : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (n : ℂ) ^ ν, by simp⟩

theorem powC_apply {ν : ℂ} {n : ℕ} (hn : n ≠ 0) : powC ν n = (n : ℂ) ^ ν := by
  simp [powC, hn]

theorem isMultiplicative_powC (ν : ℂ) : (powC ν).IsMultiplicative := by
  refine ⟨by simp [powC], fun {m n} _ => ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp [powC]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [powC]
  rw [powC_apply (mul_ne_zero hm hn), powC_apply hm, powC_apply hn, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow]

theorem powC_prime_pow {p : ℕ} (hp : p.Prime) (ν : ℂ) (k : ℕ) :
    powC ν (p ^ k) = ((p : ℂ) ^ ν) ^ k := by
  rw [powC_apply (pow_ne_zero k hp.ne_zero), Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
    Complex.cpow_nat_mul]

theorem bell_powC {p : ℕ} (hp : p.Prime) (ν : ℂ) :
    bell p (powC ν) = geomSeries ((p : ℂ) ^ ν) := by
  ext k
  rw [coeff_bell, powC_prime_pow hp]
  simp [geomSeries]

/-- `σ_ν = ζ * n^ν`, the sum of the `ν`-th powers of the divisors, for complex `ν`. -/
noncomputable def sigmaC (ν : ℂ) : ArithmeticFunction ℂ := ζC * powC ν

/-! ## The power series identity -/

/-! ## Functions supported on the squares -/

/-! ## L-series -/

/-! ## Ramanujan's formula -/

end TauTrack
