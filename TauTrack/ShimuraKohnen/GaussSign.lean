
import TauTrack.Braiding.RankOne
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Complex.Log
import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Backport.Patch.Mathlib.Data.Nat.Squarefree
import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Backport.Patch.Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
import Backport.Patch.Mathlib.RingTheory.Int.Basic
import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
import Backport.Patch.Mathlib.RingTheory.Trace.Basic
import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic


/-!
Derives Gauss's exact sign of the quadratic Gauss sum at every odd prime `p` directly from
`TauTrack.Braiding.rankOneModule_gaussSum_eq` (`∑_{μ mod 2N} e(μ²/4N) = (1 + i)√N`), and
combines the prime factors via quadratic reciprocity into the product identity needed for
uniform Weil-representation intertwining (`TwistAllD`).

* `eRat m n`: additive character `exp(2πi n / m)` on `ℤ` with `m`-periodicity (`eRat_add_mul`)
  and orthogonality on `ZMod m` (`sum_eRat_zmod`).
* `sum_eRat_sq_prime`: `∑_{x mod p} e(x²/p) = (1 or i) · √p` for every odd prime `p`, by
  splitting `ZMod (2p) ≃ ZMod p × ZMod 2` in `rankOneModule_gaussSum_eq p`.
* `quadGaussP_eq`: `∑_{x mod p} (x/p) e(x/p) = (1 or i) · √p`, via fiberwise counting of
  `y ↦ y²` on `ZMod p`.
* `quadGaussP_shift` and `sum_eRat_quad_prime`: shifted Gauss sum and complete quadratic sum
  `∑_{x mod p} e((Ax² + Bx)/p)` for `p ∤ A`.
* `prod_odd_gauss_reciprocity`: for any finite set `S` of odd primes with product `m = ∏ p ∈ S, p`,
  `∏_{p ∈ S} ((m/p) / p) · conj(g_p) = (if m % 4 = 1 then 1 else −i) · √m`.

Sources: C. F. Gauss, *Summatio quarumdam serierum singularium* (1811); K. Ireland and M. Rosen,
*A Classical Introduction to Modern Number Theory*, Ch. 6.
-/

open Complex
open scoped Real

namespace TauTrack.ShimuraKohnen

open TauTrack.Braiding (rankOneModule_gaussSum_eq rankOneModule_gaussSum_eq_sum)

/-! ## The additive character `e(n / m)` -/

/-- `e(n / m) = exp(2πi n / m)`. -/
noncomputable def eRat (m : ℕ) (n : ℤ) : ℂ :=
  cexp (2 * π * I * (n : ℂ) / m)

theorem eRat_zero (m : ℕ) : eRat m 0 = 1 := by
  simp [eRat]

theorem eRat_add (m : ℕ) (a b : ℤ) : eRat m (a + b) = eRat m a * eRat m b := by
  unfold eRat
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem eRat_mul_self {m : ℕ} (hm : m ≠ 0) (k : ℤ) : eRat m (m * k) = 1 := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  unfold eRat
  have h : 2 * π * I * (((m : ℤ) * k : ℤ) : ℂ) / m = (k : ℂ) * (2 * π * I) := by
    push_cast
    field_simp [hmC]
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

theorem eRat_add_mul {m : ℕ} (hm : m ≠ 0) (a k : ℤ) : eRat m (a + m * k) = eRat m a := by
  rw [eRat_add, eRat_mul_self hm, mul_one]

theorem eRat_congr {m : ℕ} (hm : m ≠ 0) {a b : ℤ} (h : (a : ZMod m) = (b : ZMod m)) :
    eRat m a = eRat m b := by
  have hd : (m : ℤ) ∣ a - b := (ZMod.intCast_eq_intCast_iff_dvd_sub b a m).mp h.symm
  obtain ⟨k, hk⟩ := hd
  have hab : a = b + m * k := by linarith
  rw [hab, eRat_add_mul hm]

theorem eRat_emod {m : ℕ} (hm : m ≠ 0) (a : ℤ) : eRat m (a % m) = eRat m a :=
  eRat_congr hm (by simp)

theorem eRat_pow (m : ℕ) (a : ℤ) (k : ℕ) : eRat m a ^ k = eRat m (a * k) := by
  unfold eRat
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem eRat_eq_one_iff {m : ℕ} (hm : 0 < m) (a : ℤ) : eRat m a = 1 ↔ (m : ℤ) ∣ a := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  unfold eRat
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h1 : (a : ℂ) / m = k := by
      have h2pi : (2 * π * I : ℂ) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
      apply mul_left_cancel₀ h2pi
      calc 2 * π * I * ((a : ℂ) / m) = 2 * π * I * a / m := by ring
        _ = k * (2 * π * I) := hk
        _ = 2 * π * I * k := by ring
    have h2 : (a : ℂ) = (m : ℂ) * k := by
      have := congrArg (· * (m : ℂ)) h1
      simpa [div_mul_cancel₀ _ hmC, mul_comm] using this
    have h3 : (a : ℤ) = (m : ℤ) * k := by exact_mod_cast h2
    exact ⟨k, h3⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    field_simp [hmC]

/-- **Orthogonality on `ZMod m`**: `∑_{x mod m} e(ax/m) = m` if `m ∣ a`, else `0`. -/
theorem sum_eRat_zmod {m : ℕ} [NeZero m] (a : ℤ) :
    ∑ x : ZMod m, eRat m (a * x.val) = if (m : ℤ) ∣ a then (m : ℂ) else 0 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  by_cases hd : (m : ℤ) ∣ a
  · simp only [hd, ↓reduceIte]
    have hterm : ∀ x : ZMod m, eRat m (a * x.val) = 1 := fun x ↦ by
      obtain ⟨k, rfl⟩ := hd
      rw [mul_assoc]
      exact eRat_mul_self hm.ne' _
    simp_rw [hterm]
    simp
  · simp only [hd, ↓reduceIte]
    have hne : eRat m a ≠ 1 := (eRat_eq_one_iff hm a).not.mpr hd
    have hshift : eRat m a * ∑ x : ZMod m, eRat m (a * x.val) =
        ∑ x : ZMod m, eRat m (a * x.val) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
        (Equiv.sum_comp (Equiv.addLeft (1 : ZMod m))
          (fun x : ZMod m ↦ eRat m (a * x.val)))
      rw [← eRat_add]
      refine eRat_congr hm.ne' ?_
      change ((a + a * (x.val : ℤ) : ℤ) : ZMod m) = ((a * ((1 + x).val : ℤ) : ℤ) : ZMod m)
      push_cast
      simp [mul_add]
    have h0 : (eRat m a - 1) * ∑ x : ZMod m, eRat m (a * x.val) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)

/-! ## Gauss's quadratic Gauss sum sign at every odd prime -/

/-- The odd-prime quadratic Gauss sum `g_p = ∑_{x mod p} (x/p) e(x/p)`. -/
noncomputable def quadGaussP (p : ℕ) [NeZero p] : ℂ :=
  ∑ x : ZMod p, (jacobiSym x.val p : ℂ) * eRat p x.val

/-- Bijection `ZMod p × ZMod 2 ≃ ZMod (2 * p)` via `(y, ε) ↦ 2y + pε` for odd `p`. -/
noncomputable def zmodOddTwoEquiv (p : ℕ) [NeZero p] (hodd : Odd p) :
    ZMod p × ZMod 2 ≃ ZMod (2 * p) := by
  have hp2 : Nat.Coprime p 2 := by
    obtain ⟨k, rfl⟩ := hodd
    exact Nat.Coprime.symm (by simp)
  haveI : NeZero (2 * p) := ⟨by obtain ⟨k, rfl⟩ := hodd; omega⟩
  refine Equiv.ofBijective (fun q : ZMod p × ZMod 2 ↦ (2 * q.1.val + p * q.2.val : ZMod (2 * p)))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩)
  · intro ⟨y1, e1⟩ ⟨y2, e2⟩ h
    have hd : (2 * p : ℤ) ∣ (2 * (y1.val : ℤ) + p * e1.val) - (2 * y2.val + p * e2.val) := by
      have h' : ((2 * (y1.val : ℤ) + p * e1.val : ℤ) : ZMod (2 * p)) =
          ((2 * (y2.val : ℤ) + p * e2.val : ℤ) : ZMod (2 * p)) := by
        simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using h
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2 * p)).mp h'.symm
    have he : e1 = e2 := by
      have h2 : (2 : ℤ) ∣ (p : ℤ) * ((e1.val : ℤ) - e2.val) := by
        obtain ⟨k, hk⟩ := hd
        refine ⟨(p : ℤ) * k - ((y1.val : ℤ) - y2.val), ?_⟩
        linarith
      have hcop : IsCoprime (2 : ℤ) p := by exact_mod_cast hp2.symm.isCoprime
      have h2e : (2 : ℤ) ∣ (e1.val : ℤ) - e2.val := hcop.dvd_of_dvd_mul_left h2
      have hlt1 := ZMod.val_lt e1
      have hlt2 := ZMod.val_lt e2
      exact ZMod.val_injective 2 (by omega)
    subst he
    have hy : y1 = y2 := by
      have hp' : (p : ℤ) ∣ 2 * ((y1.val : ℤ) - y2.val) := by
        obtain ⟨k, hk⟩ := hd
        refine ⟨2 * k, ?_⟩
        linarith
      have hcop : IsCoprime (p : ℤ) 2 := by exact_mod_cast hp2.isCoprime
      have hpy : (p : ℤ) ∣ (y1.val : ℤ) - y2.val := hcop.dvd_of_dvd_mul_left hp'
      have hlt1 := ZMod.val_lt y1
      have hlt2 := ZMod.val_lt y2
      have h0 : (y1.val : ℤ) - y2.val = 0 := by
        obtain ⟨r, hr⟩ := hpy
        rcases lt_trichotomy r 0 with hneg | rfl | hpos
        · nlinarith
        · linarith
        · nlinarith
      exact ZMod.val_injective p (by omega)
    rw [hy]
  · simp [ZMod.card, mul_comm]

theorem cexp_pi_mul_odd_div_two (p : ℕ) (hodd : Odd p) :
    cexp (2 * π * I * (p : ℂ) / 4) = if p % 4 = 1 then I else -I := by
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨k, rfl⟩ := hodd; omega
  rcases hp4 with h1 | h3
  · simp only [h1, ↓reduceIte]
    have hdiv : (p : ℂ) = 4 * ((p / 4 : ℕ) : ℂ) + 1 := by
      exact_mod_cast (by omega : p = 4 * (p / 4) + 1)
    rw [hdiv, show 2 * π * I * (4 * ((p / 4 : ℕ) : ℂ) + 1) / 4 =
        ((p / 4 : ℕ) : ℂ) * (2 * π * I) + π / 2 * I by ring,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul, Complex.exp_pi_div_two_mul_I]
  · simp only [show p % 4 ≠ 1 by omega, ↓reduceIte]
    have hdiv : (p : ℂ) = 4 * ((p / 4 : ℕ) : ℂ) + 3 := by
      exact_mod_cast (by omega : p = 4 * (p / 4) + 3)
    rw [hdiv, show 2 * π * I * (4 * ((p / 4 : ℕ) : ℂ) + 3) / 4 =
        ((p / 4 + 1 : ℕ) : ℂ) * (2 * π * I) + -(π / 2) * I by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul,
      show -(π / 2 : ℂ) * I = -(π / 2 * I) by ring, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, inv_I]

/-- **Gauss's quadratic exponential sum at every odd `n`**:
`∑_{y mod n} e(y²/n) = (1 if n ≡ 1 mod 4 else i) · √n`. -/
theorem sum_eRat_sq_odd {n : ℕ} [NeZero n] (hodd : Odd n) :
    ∑ y : ZMod n, eRat n ((y.val : ℤ) ^ 2) =
      (if n % 4 = 1 then (1 : ℂ) else I) * (Real.sqrt n : ℂ) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have hG : ∑ μ : ZMod (2 * n), cexp (2 * π * I * ((μ.val : ℂ) ^ 2 / (4 * n))) =
      (1 + I) * (Real.sqrt n : ℂ) := by
    rw [← rankOneModule_gaussSum_eq_sum n, rankOneModule_gaussSum_eq n]
  have hbij : ∑ μ : ZMod (2 * n), cexp (2 * π * I * ((μ.val : ℂ) ^ 2 / (4 * n))) =
      ∑ q : ZMod n × ZMod 2,
        cexp (2 * π * I * (((zmodOddTwoEquiv n hodd q).val : ℂ) ^ 2 / (4 * n))) :=
    (Equiv.sum_comp (zmodOddTwoEquiv n hodd) _).symm
  have hterm : ∀ q : ZMod n × ZMod 2,
      cexp (2 * π * I * (((zmodOddTwoEquiv n hodd q).val : ℂ) ^ 2 / (4 * n))) =
        eRat n ((q.1.val : ℤ) ^ 2) * cexp (2 * π * I * ((n : ℂ) * (q.2.val : ℂ) ^ 2) / 4) := by
    intro ⟨y, e⟩
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    set m : ℕ := (zmodOddTwoEquiv n hodd (y, e)).val
    have hm : (m : ZMod (2 * n)) = (2 * y.val + n * e.val : ZMod (2 * n)) := by
      simp [m, zmodOddTwoEquiv]
    have hd : (2 * n : ℤ) ∣ (m : ℤ) - (2 * y.val + n * e.val) := by
      have h' : ((m : ℤ) : ZMod (2 * n)) = ((2 * (y.val : ℤ) + n * e.val : ℤ) : ZMod (2 * n)) := by
        simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hm
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2 * n)).mp h'.symm
    obtain ⟨k, hk⟩ := hd
    have hsq : (m : ℤ) ^ 2 = (2 * (y.val : ℤ) + n * e.val) ^ 2 +
        4 * (n : ℤ) * (k * (2 * y.val + n * e.val + n * k)) := by
      have hm_eq : (m : ℤ) = (2 * y.val + n * e.val) + 2 * n * k := by linarith
      rw [hm_eq]
      ring
    have hexp : 2 * π * I * ((m : ℂ) ^ 2 / (4 * n)) =
        2 * π * I * (((y.val : ℤ) ^ 2 : ℤ) : ℂ) / n +
        2 * π * I * ((n : ℂ) * (e.val : ℂ) ^ 2) / 4 +
        ((k * (2 * y.val + n * e.val + n * k) + (y.val : ℤ) * e.val : ℤ) : ℂ) *
          (2 * π * I) := by
      have hsqC : ((m : ℂ) ^ 2) = (2 * (y.val : ℂ) + n * e.val) ^ 2 +
          4 * (n : ℂ) * ((k : ℂ) * (2 * y.val + n * e.val + n * k)) := by
        exact_mod_cast hsq
      rw [hsqC]
      push_cast
      field_simp [hnC]
      ring
    rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, eRat]
  rw [hbij] at hG
  simp_rw [hterm] at hG
  rw [Fintype.sum_prod_type] at hG
  dsimp only at hG
  simp_rw [← Finset.mul_sum] at hG
  rw [← Finset.sum_mul] at hG
  have hesum : ∑ e : ZMod 2, cexp (2 * π * I * ((n : ℂ) * (e.val : ℂ) ^ 2) / 4) =
      1 + if n % 4 = 1 then I else -I := by
    change ∑ e : Fin 2, cexp (2 * π * I * ((n : ℂ) * (e.val : ℂ) ^ 2) / 4) = _
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Nat.cast_zero, zero_pow two_ne_zero, mul_zero, zero_div,
      Complex.exp_zero, Fin.val_one, Nat.cast_one, one_pow, mul_one]
    rw [cexp_pi_mul_odd_div_two n hodd]
  rw [hesum] at hG
  by_cases h1 : n % 4 = 1
  · simp only [h1, ↓reduceIte] at hG ⊢
    have hne : (1 + I : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      norm_num at this
    exact mul_right_cancel₀ hne (by linear_combination hG)
  · simp only [h1, ↓reduceIte] at hG ⊢
    have hne : (1 - I : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      norm_num at this
    have h1I : (1 + I : ℂ) = I * (1 - I) := by linear_combination I_sq
    rw [← sub_eq_add_neg, h1I] at hG
    exact mul_right_cancel₀ hne (by linear_combination hG)

/-- Number of square roots of `x` in `ZMod p` for odd prime `p` is `1 + (x/p)`. -/
theorem card_sq_eq_zmod_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (x : ZMod p) :
    ((Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = x).card : ℂ) =
      1 + (jacobiSym x.val p : ℂ) := by
  have hp_prime : p.Prime := Fact.out
  have hleg : jacobiSym x.val p = legendreSym p x.val :=
    (jacobiSym.legendreSym.to_jacobiSym p x.val).symm
  rw [hleg]
  by_cases hx0 : x = 0
  · subst hx0
    have hfilt : (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = (0 : ZMod p)) = {0} := by
      ext y
      simp
    rw [hfilt, Finset.card_singleton]
    simp [legendreSym.at_zero]
  · have hx_cast : ((x.val : ℤ) : ZMod p) = x := by simp
    by_cases hsq : IsSquare x
    · obtain ⟨r, hr⟩ := hsq
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact hx0 (by simpa using hr)
      have hrne : r ≠ -r := by
        intro h
        have h2r : (2 : ZMod p) * r = 0 := by linear_combination h
        have h20 : (2 : ZMod p) ≠ 0 := by
          intro h2
          have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
          exact hp ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hd)
        exact (mul_eq_zero.mp h2r).elim h20 hr0
      have hfilt : (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = x) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hfilt, Finset.card_pair hrne]
      have hleg1 : legendreSym p x.val = 1 :=
        (legendreSym.eq_one_iff p (by rwa [hx_cast])).mpr (by rw [hx_cast]; exact ⟨r, hr⟩)
      rw [hleg1]
      norm_num
    · have hfilt : (Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = x) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy
        exact hsq ⟨y, by rw [← hy, sq]⟩
      rw [hfilt, Finset.card_empty]
      have hlegm : legendreSym p x.val = -1 :=
        (legendreSym.eq_neg_one_iff p).mpr (by rwa [hx_cast])
      rw [hlegm]
      norm_num

/-- **Gauss's sign theorem for odd primes**:
`∑_{x mod p} (x/p) e(x/p) = (1 if p ≡ 1 mod 4 else i) · √p`. -/
theorem quadGaussP_eq (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    quadGaussP p = (if p % 4 = 1 then (1 : ℂ) else I) * (Real.sqrt p : ℂ) := by
  have hp_prime : p.Prime := Fact.out
  have hodd : Odd p := hp_prime.odd_of_ne_two hp
  have h1 : ∑ y : ZMod p, eRat p ((y.val : ℤ) ^ 2) =
      ∑ x : ZMod p, (1 + (jacobiSym x.val p : ℂ)) * eRat p x.val := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (ZMod p))) (t := (Finset.univ : Finset (ZMod p)))
      (g := fun y : ZMod p ↦ y ^ 2) (f := fun y : ZMod p ↦ eRat p ((y.val : ℤ) ^ 2))
      (fun _ _ ↦ Finset.mem_univ _)
    rw [← hfib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hconst : ∀ y ∈ Finset.univ.filter (fun y : ZMod p ↦ y ^ 2 = x),
        eRat p ((y.val : ℤ) ^ 2) = eRat p x.val := fun y hy ↦ by
      have hyx : y ^ 2 = x := (Finset.mem_filter.mp hy).2
      refine eRat_congr hp_prime.ne_zero ?_
      simpa using hyx
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_sq_eq_zmod_prime hp x]
  have h0 : ∑ x : ZMod p, eRat p x.val = 0 := by
    have h := sum_eRat_zmod (m := p) 1
    simp only [one_mul] at h
    have hndvd : ¬ ((p : ℤ) ∣ 1) := by
      intro hd
      have := Int.le_of_dvd zero_lt_one hd
      have := hp_prime.two_le
      omega
    simpa [hndvd] using h
  rw [← sum_eRat_sq_odd hodd, h1]
  simp_rw [add_mul, one_mul]
  rw [Finset.sum_add_distrib, h0, zero_add]
  rfl

/-- **Shifted quadratic Gauss sum at an odd prime**:
`∑_{x mod p} (x/p) e(ux/p) = (u/p) · g_p`. -/
theorem quadGaussP_shift (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (u : ℤ) :
    ∑ x : ZMod p, (jacobiSym x.val p : ℂ) * eRat p (u * x.val) =
      (jacobiSym u p : ℂ) * quadGaussP p := by
  have hp_prime : p.Prime := Fact.out
  by_cases hu : (p : ℤ) ∣ u
  · have hj0 : jacobiSym u p = 0 := by
      rw [jacobiSym.mod_left, Int.emod_eq_zero_of_dvd hu, jacobiSym.zero_left hp_prime.one_lt]
    rw [hj0, Int.cast_zero, zero_mul]
    have he1 : ∀ x : ZMod p, eRat p (u * x.val) = 1 := fun x ↦ by
      obtain ⟨k, rfl⟩ := hu
      rw [mul_assoc]
      exact eRat_mul_self hp_prime.ne_zero _
    simp_rw [he1, mul_one]
    have hsum : ∑ x : ZMod p, (1 + (jacobiSym x.val p : ℂ)) = (p : ℂ) := by
      simp_rw [← card_sq_eq_zmod_prime hp]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (ZMod p))) (t := (Finset.univ : Finset (ZMod p)))
        (g := fun y : ZMod p ↦ y ^ 2) (f := fun _ : ZMod p ↦ (1 : ℂ))
        (fun _ _ ↦ Finset.mem_univ _)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, ZMod.card] at hfib
      exact hfib
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one] at hsum
    linear_combination hsum
  · -- `u` is a unit in `ZMod p`: substitute `x ↦ u⁻¹ * x`.
    have hu0 : (u : ZMod p) ≠ 0 := by
      intro h0
      exact hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp h0)
    have hbij := Equiv.sum_comp (Equiv.mulLeft₀ (u : ZMod p)⁻¹ (inv_ne_zero hu0))
      (fun x : ZMod p ↦ (jacobiSym x.val p : ℂ) * eRat p (u * x.val))
    rw [← hbij, quadGaussP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Equiv.mulLeft₀_apply]
    have hmul_e : eRat p (u * ((u : ZMod p)⁻¹ * x).val) = eRat p x.val := by
      refine eRat_congr hp_prime.ne_zero ?_
      simp [mul_inv_cancel_left₀ hu0]
    have hj_inv : jacobiSym ((u : ZMod p)⁻¹ * x).val p =
        jacobiSym u p * jacobiSym x.val p := by
      have hmul_u : jacobiSym u p * jacobiSym ((u : ZMod p)⁻¹ * x).val p =
          jacobiSym x.val p := by
        rw [← jacobiSym.mul_left, jacobiSym.mod_left (u * _), jacobiSym.mod_left x.val]
        congr 1
        have hEq : ((u * ((u : ZMod p)⁻¹ * x).val : ℤ) : ZMod p) =
            ((x.val : ℤ) : ZMod p) := by
          simp [mul_inv_cancel_left₀ hu0]
        have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp hEq.symm
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
      have hu_sq : jacobiSym u p * jacobiSym u p = 1 := by
        rw [← jacobiSym.legendreSym.to_jacobiSym]
        rcases legendreSym.eq_one_or_neg_one p (by simpa using hu0) with h1 | h1 <;>
          simp [h1]
      calc jacobiSym ((u : ZMod p)⁻¹ * x).val p
          = (jacobiSym u p * jacobiSym u p) *
              jacobiSym ((u : ZMod p)⁻¹ * x).val p := by rw [hu_sq, one_mul]
        _ = jacobiSym u p * (jacobiSym u p *
              jacobiSym ((u : ZMod p)⁻¹ * x).val p) := by ring
        _ = jacobiSym u p * jacobiSym x.val p := by rw [hmul_u]
    rw [hmul_e, hj_inv, Int.cast_mul]
    ring

theorem zmod_complete_square {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {A : ℤ}
    (hA : ¬ ((p : ℤ) ∣ A)) (B : ℤ) (x : ZMod p) :
    (A : ZMod p) * (x - (B : ZMod p) * (2 * (A : ZMod p))⁻¹) ^ 2 +
        (B : ZMod p) * (x - (B : ZMod p) * (2 * (A : ZMod p))⁻¹) =
      (A : ZMod p) * x ^ 2 + -((B : ZMod p) ^ 2 * (4 * (A : ZMod p))⁻¹) := by
  have hp_prime : p.Prime := Fact.out
  have hA0 : (A : ZMod p) ≠ 0 := fun h ↦ hA ((ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp h)
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    exact hp ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hd)
  have h2A0 : (2 * (A : ZMod p)) ≠ 0 := mul_ne_zero h20 hA0
  set s : ZMod p := (B : ZMod p) * (2 * (A : ZMod p))⁻¹
  have h40 : (4 * (A : ZMod p)) ≠ 0 := by
    rw [show (4 * (A : ZMod p)) = 2 * (2 * (A : ZMod p)) by ring]
    exact mul_ne_zero h20 h2A0
  have h2Ai : (2 * (A : ZMod p)) * (2 * (A : ZMod p))⁻¹ = 1 := mul_inv_cancel₀ h2A0
  have h4 : (4 * (A : ZMod p))⁻¹ = ((2 * (A : ZMod p))⁻¹) ^ 2 * (A : ZMod p) := by
    apply mul_left_cancel₀ h40
    rw [mul_inv_cancel₀ h40]
    linear_combination -((2 * (A : ZMod p)) * (2 * (A : ZMod p))⁻¹ + 1) * h2Ai
  have hsA : 2 * (A : ZMod p) * s = (B : ZMod p) := by
    simp only [s]
    rw [← mul_assoc, mul_comm (2 * (A : ZMod p)) (B : ZMod p), mul_assoc, h2Ai, mul_one]
  have hsA2 : (A : ZMod p) * s ^ 2 = (B : ZMod p) ^ 2 * (4 * (A : ZMod p))⁻¹ := by
    rw [h4]
    simp only [s]
    ring
  linear_combination (s - x) * hsA - hsA2

/-- `∑_{x mod p} e(A x² / p) = (A/p) · g_p` for odd prime `p` and `p ∤ A`. -/
theorem sum_eRat_mul_sq_prime (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {A : ℤ}
    (hA : ¬ ((p : ℤ) ∣ A)) :
    ∑ x : ZMod p, eRat p (A * (x.val : ℤ) ^ 2) = (jacobiSym A p : ℂ) * quadGaussP p := by
  have hp_prime : p.Prime := Fact.out
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (ZMod p))) (t := (Finset.univ : Finset (ZMod p)))
    (g := fun y : ZMod p ↦ y ^ 2) (f := fun y : ZMod p ↦ eRat p (A * (y.val : ℤ) ^ 2))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfib]
  have hterm : ∀ x : ZMod p,
      ∑ y ∈ Finset.univ.filter (fun y : ZMod p ↦ y ^ 2 = x), eRat p (A * (y.val : ℤ) ^ 2) =
        (1 + (jacobiSym x.val p : ℂ)) * eRat p (A * x.val) := fun x ↦ by
    have hc : ∀ y ∈ Finset.univ.filter (fun y : ZMod p ↦ y ^ 2 = x),
        eRat p (A * (y.val : ℤ) ^ 2) = eRat p (A * x.val) := fun y hy ↦ by
      refine eRat_congr hp_prime.ne_zero ?_
      have hyx : y ^ 2 = x := (Finset.mem_filter.mp hy).2
      simpa using congrArg ((A : ZMod p) * ·) hyx
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, card_sq_eq_zmod_prime hp x]
  simp_rw [hterm, add_mul, one_mul]
  rw [Finset.sum_add_distrib, sum_eRat_zmod (m := p) A]
  simp only [hA, ↓reduceIte, zero_add]
  exact quadGaussP_shift p hp A

/-- **Complete quadratic exponential sum mod `p`**: for `p ∤ A`,
`∑_{x mod p} e((Ax² + Bx)/p) = (A/p) · g_p · e(-B² (4A)⁻¹ / p)`. -/
theorem sum_eRat_quad_prime (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {A : ℤ} (hA : ¬ ((p : ℤ) ∣ A))
    (B : ℤ) :
    ∑ x : ZMod p, eRat p (A * (x.val : ℤ) ^ 2 + B * x.val) =
      (jacobiSym A p : ℂ) * quadGaussP p *
        eRat p (-(B ^ 2 * (((4 * A : ZMod p)⁻¹).val : ℤ))) := by
  have hp_prime : p.Prime := Fact.out
  let s : ZMod p := (B : ZMod p) * (2 * (A : ZMod p))⁻¹
  have hshift := Equiv.sum_comp (Equiv.subRight s)
    (fun x : ZMod p ↦ eRat p (A * (x.val : ℤ) ^ 2 + B * x.val))
  rw [← hshift]
  have hcomp : ∀ x : ZMod p,
      eRat p (A * ((x - s).val : ℤ) ^ 2 + B * (x - s).val) =
        eRat p (A * (x.val : ℤ) ^ 2) * eRat p (-(B ^ 2 * (((4 * A : ZMod p)⁻¹).val : ℤ))) := by
    intro x
    rw [← eRat_add]
    refine eRat_congr hp_prime.ne_zero ?_
    simp only [Int.cast_add, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      ZMod.natCast_zmod_val]
    exact zmod_complete_square hp hA B x
  simp_rw [Equiv.subRight_apply, hcomp]
  rw [← Finset.sum_mul, sum_eRat_mul_sq_prime p hp hA]

/-! ## Reciprocity product over a finite set of odd primes -/

/-- Sign of `conj(g_m)` for odd `m`: `1` if `m ≡ 1 mod 4`, `−i` if `m ≡ 3 mod 4`. -/
noncomputable def oddConjSign (m : ℕ) : ℂ :=
  if m % 4 = 1 then 1 else -I

theorem conj_quadGaussP_eq (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (jacobiSym (-1) p : ℂ) * quadGaussP p = oddConjSign p * (Real.sqrt p : ℂ) := by
  have hp_prime : p.Prime := Fact.out
  have hodd : Odd p := hp_prime.odd_of_ne_two hp
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨k, rfl⟩ := hodd; omega
  rw [quadGaussP_eq p hp, oddConjSign, jacobiSym.at_neg_one hodd]
  rcases hp4 with h1 | h3
  · simp [h1, ZMod.χ₄_nat_one_mod_four h1]
  · simp [show p % 4 ≠ 1 by omega, ZMod.χ₄_nat_three_mod_four h3]

theorem jacobiSym_mul_oddConjSign {a b : ℕ} (ha : Odd a) (hb : Odd b) (hcop : Nat.Coprime a b) :
    (jacobiSym a b : ℂ) * (jacobiSym b a : ℂ) * oddConjSign a * oddConjSign b =
      oddConjSign (a * b) := by
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by obtain ⟨k, rfl⟩ := ha; omega
  have hb4 : b % 4 = 1 ∨ b % 4 = 3 := by obtain ⟨k, rfl⟩ := hb; omega
  have hsq : (jacobiSym b a : ℂ) ^ 2 = 1 := by
    have hg : ((b : ℤ)).gcd a = 1 := by
      exact hcop.symm.gcd_eq_one
    exact_mod_cast jacobiSym.sq_one hg
  rcases ha4 with ha1 | ha3 <;> rcases hb4 with hb1 | hb3
  · have hrec : jacobiSym a b = jacobiSym b a :=
      jacobiSym.quadratic_reciprocity_one_mod_four ha1 hb
    have hab : (a * b) % 4 = 1 := by rw [Nat.mul_mod, ha1, hb1]
    simp only [hrec, oddConjSign, ha1, hb1, hab, ↓reduceIte]
    linear_combination hsq
  · have hrec : jacobiSym a b = jacobiSym b a :=
      jacobiSym.quadratic_reciprocity_one_mod_four ha1 hb
    have hab : (a * b) % 4 ≠ 1 := by rw [Nat.mul_mod, ha1, hb3]; norm_num
    simp only [hrec, oddConjSign, ha1, show b % 4 ≠ 1 by omega, hab, ↓reduceIte]
    linear_combination (-I) * hsq
  · have hrec : jacobiSym a b = jacobiSym b a :=
      jacobiSym.quadratic_reciprocity_one_mod_four' ha hb1
    have hab : (a * b) % 4 ≠ 1 := by rw [Nat.mul_mod, ha3, hb1]; norm_num
    simp only [hrec, oddConjSign, show a % 4 ≠ 1 by omega, hb1, hab, ↓reduceIte]
    linear_combination (-I) * hsq
  · have hrec : jacobiSym a b = -jacobiSym b a :=
      jacobiSym.quadratic_reciprocity_three_mod_four ha3 hb3
    have hab : (a * b) % 4 = 1 := by rw [Nat.mul_mod, ha3, hb3]
    simp only [hrec, Int.cast_neg, oddConjSign, show a % 4 ≠ 1 by omega, show b % 4 ≠ 1 by omega,
      hab, ↓reduceIte]
    linear_combination hsq - (jacobiSym b a : ℂ) ^ 2 * I_sq

/-- **Reciprocity product of odd-prime Gauss sums**: for any finite set `S` of odd primes with
`m = ∏ p ∈ S, p`,
`∏_{p ∈ S} ((m / p) / p) · conj(g_p) = oddConjSign m · √m`. -/
theorem prod_odd_gauss_reciprocity (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    ∏ p ∈ S, (jacobiSym ((∏ q ∈ S, q) / p : ℕ) p : ℂ) * (oddConjSign p * (Real.sqrt p : ℂ)) =
      oddConjSign (∏ q ∈ S, q) * (Real.sqrt (∏ q ∈ S, q : ℕ) : ℂ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [oddConjSign]
  | insert p s hp ih =>
    have hp_pr : p.Prime := (hS p (Finset.mem_insert_self p s)).1
    have hp_ne2 : p ≠ 2 := (hS p (Finset.mem_insert_self p s)).2
    have hs : ∀ q ∈ s, q.Prime ∧ q ≠ 2 := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    set m : ℕ := ∏ q ∈ s, q
    have hcop_all : ∀ q ∈ s, Nat.Coprime p q := fun q hq ↦
      (Nat.coprime_primes hp_pr (hs q hq).1).mpr (fun h ↦ hp (h ▸ hq))
    have hcop_pm : Nat.Coprime p m := Nat.Coprime.prod_right hcop_all
    have hm_odd : Odd m := by
      refine Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one fun q hq ↦ ?_
      exact (hs q hq).1.odd_of_ne_two (hs q hq).2
    have hp_odd : Odd p := hp_pr.odd_of_ne_two hp_ne2
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    rw [Nat.mul_div_cancel_left m hp_pr.pos]
    have hq_term : ∀ q ∈ s,
        (jacobiSym ((p * m) / q : ℕ) q : ℂ) * (oddConjSign q * (Real.sqrt q : ℂ)) =
          (jacobiSym p q : ℂ) *
            ((jacobiSym (m / q : ℕ) q : ℂ) * (oddConjSign q * (Real.sqrt q : ℂ))) := by
      intro q hq
      have hqdvd : q ∣ m := Finset.dvd_prod_of_mem _ hq
      rw [Nat.mul_div_assoc p hqdvd, Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]
      ring
    rw [Finset.prod_congr rfl hq_term, Finset.prod_mul_distrib, ih hs]
    have hprod_jac : ∏ q ∈ s, (jacobiSym p q : ℂ) = (jacobiSym p m : ℂ) := by
      rw [← Int.cast_prod]
      congr 1
      show ∏ q ∈ s, jacobiSym (p : ℤ) q = jacobiSym (p : ℤ) (∏ q ∈ s, q)
      clear hcop_pm hcop_all hp hq_term hm_odd ih hS
      induction s using Finset.induction_on with
      | empty => simp
      | insert q t hq iht =>
        have : NeZero q := ⟨(hs q (Finset.mem_insert_self q t)).1.ne_zero⟩
        have : NeZero (∏ x ∈ t, x) := ⟨Finset.prod_ne_zero_iff.mpr fun r hr ↦
          (hs r (Finset.mem_insert_of_mem hr)).1.ne_zero⟩
        rw [Finset.prod_insert hq, Finset.prod_insert hq, jacobiSym.mul_right,
          iht (fun r hr ↦ hs r (Finset.mem_insert_of_mem hr))]
    rw [hprod_jac]
    have hrec := jacobiSym_mul_oddConjSign hp_odd hm_odd hcop_pm
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p), ofReal_mul]
    linear_combination (Real.sqrt p : ℂ) * (Real.sqrt m : ℂ) * hrec

end TauTrack.ShimuraKohnen
