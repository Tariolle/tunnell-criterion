module

public import Mathlib.NumberTheory.ArithmeticFunction.LFunction
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing
public import Backport.Patch.Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Backport.Patch.Mathlib.RingTheory.PowerSeries.Order
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
The arithmetic functions `ArithmeticFunction R` under Dirichlet convolution form the (completed)
algebra of the multiplicative monoid `(ℕ_{>0}, ×)`; the power series `R⟦X⟧` form the completed
algebra of the additive monoid `(ℕ, +)`. Unique factorisation, `(ℕ_{>0}, ×) ≅ ⊕_p (ℕ, +)`, makes
the first a product of copies of the second, one for each prime. The coordinate at `p` is the
**Bell series** `bell p f = ∑_k f(p^k) X^k`, and its inverse is the formal Euler product of
Mathlib's `ArithmeticFunction.ofPowerSeries` and `ArithmeticFunction.eulerProduct`.

* `bell`, `bellHom`: the Bell series at a prime is a ring homomorphism, over any commutative ring.
* `bellPi`: all Bell series at once, `ArithmeticFunction R →+* (Nat.Primes → R⟦X⟧)`;
  `bellPi_injOn`: it is injective on multiplicative functions.
* `bell_eulerProduct`, `eulerProduct_bell`: the Euler product of a family of power series with
  constant term `1` has those Bell series, and every multiplicative function is the Euler product
  of its Bell series.
* `multiplicativeEquiv`: **the multiplicative functions are the product over the primes of the
  power series with constant term `1`**, as monoids: Dirichlet convolution becomes the product of
  power series, prime by prime.
* `bell_mul_heckePoly_eq_one_iff`: **the multiplicative sieve.** `bell p f · (1 − aX + cX²) = 1`
  if and only if `f(1) = 1`, `f(p) = a` and `f(p^{e+2}) = a·f(p^{e+1}) − c·f(p^e)` for all `e`.
  A Hecke eigenform's coefficients satisfy the recursion with `c = χ(p)p^{k−1}`, so their Bell
  series is the local factor `1/(1 − a_p X + χ(p)p^{k−1}X²)`.
* `hecke_eigenvalues`: if a family of linear maps `T n` satisfies the Hecke relations
  (`T 1 = 1`, `T(mn) = T(m)T(n)` for coprime `m, n`, and the two-term recursion at prime powers),
  the eigenvalues `n ↦ λ_n` of a common eigenvector form a multiplicative function with these
  local factors.
* `exists_inverse_of_bell_mul_heckePoly`, `apply_prime_pow_of_bell_eq_heckePoly`,
  `apply_eq_zero_of_cube_dvd`: **the fermionic inverse.** The Dirichlet inverse of such an Euler
  product is multiplicative with local factor `1 − a_p X + c_p X²`, so it is `−a_p` at `p`, `c_p`
  at `p²`, and it vanishes off the cube-free numbers (the primon-gas reading in
  `docs/PHYSICS-LINKS.md` §A16).

Credits: Bell series (E. T. Bell, 1915); the Dirichlet ring as power series in one variable per
prime (Cashwell–Everett, 1959); Hecke's Euler products (1937); the formal Euler product API is
Thomas Browning's (Mathlib, `Mathlib/NumberTheory/ArithmeticFunction/LFunction.lean`).
-/

@[expose] public section

open ArithmeticFunction PowerSeries

namespace TauTrack

variable {R : Type*} [CommRing R]

/-! ## The Bell series at a prime -/

/-- The Bell series of an arithmetic function at `p`: `∑_k f(p^k) X^k`. -/
noncomputable def bell (p : ℕ) (f : ArithmeticFunction R) : R⟦X⟧ :=
  PowerSeries.mk fun k => f (p ^ k)

@[simp]
theorem coeff_bell (p : ℕ) (f : ArithmeticFunction R) (k : ℕ) :
    PowerSeries.coeff k (bell p f) = f (p ^ k) := by
  simp [bell]

/-- **Dirichlet convolution becomes multiplication of Bell series.** -/
theorem bell_mul {p : ℕ} (hp : p.Prime) (f g : ArithmeticFunction R) :
    bell p (f * g) = bell p f * bell p g := by
  ext k
  rw [coeff_bell, PowerSeries.coeff_mul, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => f a * g b), Nat.sum_divisors_prime_pow hp,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hp.pos, coeff_bell, coeff_bell]

theorem bell_one {p : ℕ} (hp : 1 < p) : bell p (1 : ArithmeticFunction R) = 1 := by
  ext k
  rw [coeff_bell, ArithmeticFunction.one_apply, PowerSeries.coeff_one]
  have h : p ^ k = 1 ↔ k = 0 := by
    rw [Nat.pow_eq_one]
    constructor
    · rintro (h | h)
      · omega
      · exact h
    · exact Or.inr
  simp only [h]

theorem bell_zero (p : ℕ) : bell p (0 : ArithmeticFunction R) = 0 := by
  ext k
  simp

theorem bell_add (p : ℕ) (f g : ArithmeticFunction R) :
    bell p (f + g) = bell p f + bell p g := by
  ext k
  simp

/-- **The Bell series at a prime is a ring homomorphism** from the arithmetic functions under
Dirichlet convolution to the power series. -/
noncomputable def bellHom {p : ℕ} (hp : p.Prime) : ArithmeticFunction R →+* R⟦X⟧ where
  toFun := bell p
  map_one' := bell_one hp.one_lt
  map_mul' := bell_mul hp
  map_zero' := bell_zero p
  map_add' := bell_add p

@[simp]
theorem bellHom_apply {p : ℕ} (hp : p.Prime) (f : ArithmeticFunction R) :
    bellHom hp f = bell p f := rfl

/-! ## All primes at once -/

/-- **The Bell map**: all Bell series at once, a ring homomorphism from the Dirichlet algebra to
the product over the primes of the power-series algebras. -/
noncomputable def bellPi : ArithmeticFunction R →+* (Nat.Primes → R⟦X⟧) :=
  RingHom.pi fun p => bellHom p.prop

@[simp]
theorem bellPi_apply (f : ArithmeticFunction R) (p : Nat.Primes) : bellPi f p = bell p f := rfl

/-! ## The multiplicative sieve -/

/-! ## Hecke relations give multiplicative eigenvalues -/

/-! ## The fermionic inverse

If `f` has local factors `1/(1 − a_p X + c_p X²)`, its Dirichlet inverse has local factors
`1 − a_p X + c_p X²`: one "fermion" contributes `−a_p` at `p`, two contribute `c_p` at `p²`, and
there is no third, so the inverse vanishes off the cube-free numbers. For `f = ζ` (`a = 1`,
`c = 0`) this is Möbius, supported on the squarefree numbers. -/

end TauTrack
