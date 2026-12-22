
import TauTrack.GrossZagier.TunnellClassesHurwitzInterior

set_option maxHeartbeats 1600000


/-!
`GenusArith c L Do w` (`TunnellClassesHurwitzInterior`) is a finite identity between the genus
pair sum `Σ_{S ⊆ P(D)} χ_S(W⁻¹)·r_S(c n₁)·r_S(32 n₂)` over the prime discriminants of `D` and the
genus term `genusTermTw L` over the prime discriminants of the odd part `Do`. It is proved here
for every splitting `D = E·Do`, `E` an even prime discriminant, `Do` odd, `c·L = 32`, `c` a power
of two, `w = χ_E` (`genusArith_of_split`); Tunnell's two classes are `genusArith_S`
(`D = −4n`, `c = 4`, `L = 8`) and `genusArith_U` (`D = −8m`, `c = 8`, `L = 4`).

The steps (`docs/TUNNELL-CLASSES-1-2.md` §11.4, item 2):

* `primeDiscrsOf_eq_insert`: `P(E·Do) = {E} ∪ P(Do)`;
* everything is written with the non-dependent `chiSet S n = ∏_{P ∈ S} χ_P(n)`, `rSet`, `rTw`;
* `pairTerm_compl`: the term of `S` equals that of its complement (`χ_S(W) = χ_{S^c}(W)` by the
  product formula, `r_{D₁,D₂} = r_{D₂,D₁}`), so the sum is twice the sum over `S ⊆ P(Do)`;
* `rSet_insert_two_pow`: `r_{D_S, E D₂}(2^j n) = χ_{D_S}(2^j)·r̃_{D_S, D₂}(n)` (the codivisor must
  be odd);
* `sum_powerset_eq_two_pow_mul`, `oddTerm_insert`: moving a prime `p ∤ n₁` of `Do` across the
  splitting changes the term by `χ_p(−L n₁ n₂) = χ_p(n₁)² = 1`, so the sum over `S ⊆ P(Do)` is
  `2^{|T'|}` times the sum over the `S` whose primes divide `n₁`.
-/

open NumberField
open scoped nonZeroDivisors

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier.GrossGenus TauTrack.GrossZagier.GrossTraceLocal
open TauCeti.Multiquadratic
open TauTrack.S75.TwistFricke (chiD)

/-! ## Finite sums over subsets and divisors -/

section Sums

/-- Removing elements outside `q` does not change `G`. -/
theorem sum_powerset_filter_aux {α : Type*} [DecidableEq α] (q : α → Prop) [DecidablePred q]
    (G : Finset α → ℂ) :
    ∀ s : Finset α, ∑ S ∈ s.powerset, G (S.filter q) =
      2 ^ (s.filter (fun x ↦ ¬ q x)).card * ∑ A ∈ (s.filter q).powerset, G A := by
  intro s
  induction s using Finset.induction_on generalizing G with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have haq : a ∉ s.filter q := fun h ↦ ha (Finset.mem_filter.mp h).1
    by_cases hq : q a
    · have e2 : ∑ S ∈ s.powerset, G ((insert a S).filter q) =
          ∑ S ∈ s.powerset, (fun A ↦ G (insert a A)) (S.filter q) :=
        Finset.sum_congr rfl fun S _ ↦ by rw [Finset.filter_insert, if_pos hq]
      have h1 : (insert a s).filter q = insert a (s.filter q) := by
        rw [Finset.filter_insert, if_pos hq]
      have h2 : (insert a s).filter (fun x ↦ ¬ q x) = s.filter (fun x ↦ ¬ q x) := by
        rw [Finset.filter_insert, if_neg (not_not.mpr hq)]
      rw [e2, ih G, ih (fun A ↦ G (insert a A)), h1, h2, Finset.sum_powerset_insert haq]
      ring
    · have e2 : ∑ S ∈ s.powerset, G ((insert a S).filter q) =
          ∑ S ∈ s.powerset, G (S.filter q) :=
        Finset.sum_congr rfl fun S _ ↦ by rw [Finset.filter_insert, if_neg hq]
      have h1 : (insert a s).filter q = s.filter q := by
        rw [Finset.filter_insert, if_neg hq]
      have h2 : (insert a s).filter (fun x ↦ ¬ q x) = insert a (s.filter (fun x ↦ ¬ q x)) := by
        rw [Finset.filter_insert, if_pos hq]
      rw [e2, ih G, h1, h2, Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_filter.mp h).1),
        pow_succ]
      ring

/-- **Collapsing a sum over subsets**: if adding an element outside `q` never changes `G`, the sum
over all subsets of `s` is `2^{#(s \ q)}` times the sum over the subsets of `s ∩ q`. -/
theorem sum_powerset_eq_two_pow_mul {α : Type*} [DecidableEq α] (s : Finset α) (q : α → Prop)
    [DecidablePred q] (G : Finset α → ℂ)
    (hG : ∀ S ⊆ s, ∀ a ∈ s, ¬ q a → a ∉ S → G (insert a S) = G S) :
    ∑ S ∈ s.powerset, G S =
      2 ^ (s.filter (fun x ↦ ¬ q x)).card * ∑ A ∈ (s.filter q).powerset, G A := by
  have key : ∀ R : Finset α, (∀ a ∈ R, a ∈ s ∧ ¬ q a) → ∀ A ⊆ s, Disjoint A R →
      G (A ∪ R) = G A := by
    intro R
    induction R using Finset.induction_on with
    | empty => intro _ A _ _; rw [Finset.union_empty]
    | @insert a R ha ih =>
      intro hR A hA hdisj
      have haR := hR a (Finset.mem_insert_self a R)
      have hdisj' : Disjoint A R := Finset.disjoint_of_subset_right (Finset.subset_insert a R) hdisj
      have haA : a ∉ A := fun h ↦ Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self a R)
      rw [Finset.union_insert, hG (A ∪ R) (Finset.union_subset hA fun x hx ↦
          (hR x (Finset.mem_insert_of_mem hx)).1) a haR.1 haR.2
          (by simp only [Finset.mem_union, not_or]; exact ⟨haA, ha⟩),
        ih (fun x hx ↦ hR x (Finset.mem_insert_of_mem hx)) A hA hdisj']
  have hfilt : ∀ S ∈ s.powerset, G S = G (S.filter q) := by
    intro S hS
    have hS := Finset.mem_powerset.mp hS
    have h := key (S.filter (fun x ↦ ¬ q x))
      (fun a ha ↦ ⟨hS (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩)
      (S.filter q) ((Finset.filter_subset _ _).trans hS) (Finset.disjoint_filter_filter_not S S q)
    rw [Finset.filter_union_filter_not_eq] at h
    exact h
  rw [Finset.sum_congr rfl hfilt, sum_powerset_filter_aux q G s]

/-- **Divisor sums with an odd codivisor**: if `g` vanishes on even numbers and `f` is completely
multiplicative, `Σ_{d ∣ 2^j n} f(d) g(2^j n/d) = f(2^j)·Σ_{d ∣ n} f(d) g(n/d)`. -/
theorem sum_divisors_two_pow_mul (f g : ℕ → ℂ) (hf : ∀ a b, f (a * b) = f a * f b)
    (hg : ∀ x, 2 ∣ x → g x = 0) (j n : ℕ) :
    ∑ d ∈ (2 ^ j * n).divisors, f d * g (2 ^ j * n / d) =
      f (2 ^ j) * ∑ d ∈ n.divisors, f d * g (n / d) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h2 : 0 < 2 ^ j := by positivity
  rw [Finset.mul_sum]
  have hmap : ∀ d ∈ n.divisors, f (2 ^ j) * (f d * g (n / d)) =
      f (2 ^ j * d) * g (2 ^ j * n / (2 ^ j * d)) := by
    intro d _
    rw [hf, Nat.mul_div_mul_left _ _ h2]
    ring
  have hm := Finset.sum_map n.divisors ⟨(2 ^ j * ·), mul_right_injective₀ h2.ne'⟩
    (fun e ↦ f e * g (2 ^ j * n / e))
  simp only [Function.Embedding.coeFn_mk] at hm
  rw [Finset.sum_congr rfl hmap, ← hm]
  symm
  apply Finset.sum_subset
  · intro e he
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Nat.mem_divisors] at he ⊢
    obtain ⟨d, ⟨hdn, -⟩, rfl⟩ := he
    exact ⟨mul_dvd_mul_left _ hdn, by positivity⟩
  · intro e he hne
    simp only [Nat.mem_divisors] at he
    obtain ⟨⟨q, hq⟩, -⟩ := he
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hq; omega)
    have hqe : 2 ^ j * n / e = q := by rw [hq, Nat.mul_div_cancel_left _ he0]
    rw [hqe]
    by_cases hq2 : 2 ∣ q
    · rw [hg q hq2, mul_zero]
    · exfalso
      apply hne
      have hcop : Nat.Coprime (2 ^ j) q :=
        Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr (Nat.odd_iff.mpr (by omega)))
      obtain ⟨d, rfl⟩ : 2 ^ j ∣ e := hcop.dvd_of_dvd_mul_right ⟨n, by rw [hq]⟩
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Nat.mem_divisors]
      refine ⟨d, ⟨⟨q, ?_⟩, hn.ne'⟩, rfl⟩
      have : 2 ^ j * n = 2 ^ j * (d * q) := by rw [hq]; ring
      exact Nat.eq_of_mul_eq_mul_left h2 this

end Sums

/-! ## The characters `χ_P` of prime discriminants, non-dependently -/

section ChiSet

theorem chiPrime_mul (P a b : ℤ) : chiPrime P (a * b) = chiPrime P a * chiPrime P b := by
  unfold chiPrime
  split_ifs with hP
  · push_cast
    exact map_mul _ _ _
  · simp

theorem chiPrime_congr {P a b : ℤ} (h : (a : ZMod P.natAbs) = (b : ZMod P.natAbs)) :
    chiPrime P a = chiPrime P b := by
  unfold chiPrime
  split_ifs
  · rw [h]
  · rfl

/-- `χ_E` vanishes on even numbers for an even prime discriminant `E`. -/
theorem chiPrime_eq_zero_of_two_dvd {E : ℤ} (hE : IsEvenPrimeDiscriminant E) {n : ℤ}
    (hn : 2 ∣ n) : chiPrime E n = 0 := by
  have hP : IsPrimeDiscriminant E := isPrimeDiscriminant_iff.mpr (Or.inl hE)
  obtain ⟨k, rfl⟩ := hn
  have h2 : ¬ IsUnit (2 : ZMod E.natAbs) := by
    rcases isEvenPrimeDiscriminant_iff.mp hE with rfl | rfl | rfl
    · rw [show (2 : ZMod (-4 : ℤ).natAbs) = ((2 : ℕ) : ZMod 4) from rfl, ZMod.isUnit_iff_coprime]
      decide
    · rw [show (2 : ZMod (8 : ℤ).natAbs) = ((2 : ℕ) : ZMod 8) from rfl, ZMod.isUnit_iff_coprime]
      decide
    · rw [show (2 : ZMod (-8 : ℤ).natAbs) = ((2 : ℕ) : ZMod 8) from rfl, ZMod.isUnit_iff_coprime]
      decide
  have hnu : ¬ IsUnit (((2 * k : ℤ)) : ZMod E.natAbs) := by
    push_cast
    exact fun h ↦ h2 (isUnit_of_mul_isUnit_left h)
  unfold chiPrime
  rw [dif_pos hP]
  exact MulChar.map_nonunit _ hnu

/-- `χ_P(n)² = 1` for an odd prime discriminant `P` and `p ∤ n`. -/
theorem chiPrime_sq_eq_one {D : ℤ} (hfund : Int.IsFundamentalDiscr D) {P : ℤ}
    (hP : P ∈ primeDiscrsOf hfund) (hp2 : primeOfPrimeDiscr P ≠ 2) {n : ℤ}
    (hn : ¬ (primeOfPrimeDiscr P : ℤ) ∣ n) : chiPrime P n * chiPrime P n = 1 := by
  have hPd := isPrimeDiscriminant_of_mem_primeDiscrsOf hfund hP
  have : NeZero D.natAbs := neZero_natAbs_of_isFundamentalDiscr hfund
  have : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hPd.isFundamentalDiscr
  have hPabs : P.natAbs = primeOfPrimeDiscr P :=
    GrossGenusTheory.odd_primeDiscr_natAbs hfund hP hp2
  have hp := primeOfPrimeDiscr_prime hPd
  unfold chiPrime
  rw [dif_pos hPd, ← sq]
  refine GrossGenusTheory.chiD_sq_eq_one_of_coprime hPd.isFundamentalDiscr ?_
  rw [hPabs, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro h
  exact hn (Int.natCast_dvd.mpr h)

/-- The product `∏_{P ∈ S} χ_P(n)`. -/
noncomputable def chiSet (S : Finset ℤ) (n : ℤ) : ℂ := ∏ P ∈ S, chiPrime P n

theorem chiSet_mul (S : Finset ℤ) (a b : ℤ) : chiSet S (a * b) = chiSet S a * chiSet S b := by
  simp only [chiSet, chiPrime_mul, Finset.prod_mul_distrib]

theorem chiSet_insert {S : Finset ℤ} {P : ℤ} (h : P ∉ S) (n : ℤ) :
    chiSet (insert P S) n = chiPrime P n * chiSet S n :=
  Finset.prod_insert h

/-- The divisor sum `Σ_{d ∣ k} χ_S(d)·χ_T(k/d)`. -/
noncomputable def rSet (S T : Finset ℤ) (k : ℕ) : ℂ :=
  ∑ d ∈ k.divisors, chiSet S d * chiSet T (k / d : ℕ)

theorem rSet_comm (S T : Finset ℤ) (k : ℕ) : rSet S T k = rSet T S k := by
  unfold rSet
  rw [← Nat.sum_div_divisors k (fun e ↦ chiSet S e * chiSet T (k / e : ℕ))]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (Nat.mem_divisors.mp hd).2, mul_comm]

/-- The divisor sum with a weight on the codivisor, `Σ_{d ∣ n} χ_S(d)·χ_T(n/d)·w(n/d)`. -/
noncomputable def rTw (S T : Finset ℤ) (w : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, chiSet S d * (chiSet T (n / d : ℕ) * w (n / d))

/-- **`r_{D_S, E·D_T}(2^j n) = χ_S(2^j)·r̃_{S,T}(n)`** with weight `χ_E`. -/
theorem rSet_insert_two_pow {E : ℤ} (hE : IsEvenPrimeDiscriminant E) {S T : Finset ℤ}
    (hET : E ∉ T) (j n : ℕ) :
    rSet S (insert E T) (2 ^ j * n) =
      chiSet S (2 ^ j : ℕ) * rTw S T (fun k ↦ chiPrime E k) n := by
  unfold rSet rTw
  have h := sum_divisors_two_pow_mul (fun d ↦ chiSet S d) (fun x ↦ chiPrime E x * chiSet T x)
    (fun a b ↦ by push_cast; exact chiSet_mul S a b)
    (fun x hx ↦ by
      rw [chiPrime_eq_zero_of_two_dvd hE (by exact_mod_cast hx), zero_mul]) j n
  simp only [chiSet_insert hET]
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  ring

end ChiSet

/-! ## Prime discriminants of `E·Do` -/

section Split

theorem two_dvd_of_isEvenPrimeDiscriminant {E : ℤ} (hE : IsEvenPrimeDiscriminant E) :
    (2 : ℤ) ∣ E := by
  rcases isEvenPrimeDiscriminant_iff.mp hE with rfl | rfl | rfl <;> norm_num

/-- **`P(E·Do) = {E} ∪ P(Do)`** for an even prime discriminant `E` and an odd fundamental
discriminant `Do`. -/
theorem primeDiscrsOf_eq_insert {D E Do : ℤ} (hfund : Int.IsFundamentalDiscr D)
    (hDo : Int.IsFundamentalDiscr Do) (hE : IsEvenPrimeDiscriminant E) (hodd : Odd Do)
    (hDE : D = E * Do) : primeDiscrsOf hfund = insert E (primeDiscrsOf hDo) := by
  have hEnot : E ∉ primeDiscrsOf hDo := by
    intro h
    have h1 := GrossGenusTheory.dvd_of_mem_primeDiscrsOf hDo h
    exact (Int.not_even_iff_odd.mpr hodd)
      (even_iff_two_dvd.mpr ((two_dvd_of_isEvenPrimeDiscriminant hE).trans h1))
  refine hfund.existsUnique_finset_primeDiscriminant.unique (primeDiscrsOf_spec hfund) ⟨?_, ?_⟩
  · intro P hP
    rcases Finset.mem_insert.mp hP with rfl | hP
    · exact isPrimeDiscriminant_iff.mpr (Or.inl hE)
    · exact isPrimeDiscriminant_of_mem_primeDiscrsOf hDo hP
  · rw [Finset.prod_insert hEnot, primeDiscrsOf_prod hDo, hDE]

theorem not_two_dvd_of_mem_odd {Do : ℤ} (hDo : Int.IsFundamentalDiscr Do) (hodd : Odd Do)
    {P : ℤ} (hP : P ∈ primeDiscrsOf hDo) : ¬ (2 : ℤ) ∣ P := fun h ↦
  (Int.not_even_iff_odd.mpr hodd)
    (even_iff_two_dvd.mpr (h.trans (GrossGenusTheory.dvd_of_mem_primeDiscrsOf hDo hP)))

theorem primeOfPrimeDiscr_ne_two_of_odd {Do : ℤ} (hDo : Int.IsFundamentalDiscr Do)
    (hodd : Odd Do) {P : ℤ} (hP : P ∈ primeDiscrsOf hDo) : primeOfPrimeDiscr P ≠ 2 := by
  have h2 := not_two_dvd_of_mem_odd hDo hodd hP
  rw [primeOfPrimeDiscr, if_neg h2]
  intro h
  apply h2
  rw [← Int.natAbs_dvd_natAbs, h]
  norm_num

/-- `χ_E(2) ` squared: `χ_S(4^k) = 1` for a set of odd prime discriminants. -/
theorem chiSet_sq_two_pow {Do : ℤ} (hDo : Int.IsFundamentalDiscr Do) (hodd : Odd Do)
    {S : Finset ℤ} (hS : S ⊆ primeDiscrsOf hDo) (j : ℕ) :
    chiSet S (2 ^ j : ℕ) * chiSet S (2 ^ j : ℕ) = 1 := by
  rw [chiSet, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun P hP ↦ ?_
  have hP' := hS hP
  refine chiPrime_sq_eq_one hDo hP' (primeOfPrimeDiscr_ne_two_of_odd hDo hodd hP') ?_
  have hp := primeOfPrimeDiscr_prime (isPrimeDiscriminant_of_mem_primeDiscrsOf hDo hP')
  intro h
  push_cast at h
  have h2 := Int.Prime.dvd_pow' hp h
  have : primeOfPrimeDiscr P ∣ 2 := by exact_mod_cast h2
  exact primeOfPrimeDiscr_ne_two_of_odd hDo hodd hP'
    ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)

end Split

/-! ## The genus pair sum in non-dependent form -/

section PairSum

variable {D : ℤ}

/-- The value `χ_P(W)` of the genus character of a prime discriminant `P` of `D` (`1` for other
`P`). -/
noncomputable def gChar (hD_neg : D < 0) (hfund : Int.IsFundamentalDiscr D)
    (W : letI : Fact (¬ IsSquare (D : ℚ)) := ⟨QuadFieldConj.not_isSquare_rat_of_neg hD_neg⟩
      ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (P : ℤ) : ℂ :=
  letI : Fact (¬ IsSquare (D : ℚ)) := ⟨QuadFieldConj.not_isSquare_rat_of_neg hD_neg⟩
  if hP : P ∈ primeDiscrsOf hfund then
    (genusCharClassGroup hD_neg hfund (Finset.singleton_subset_iff.mpr hP) W : ℂ)
  else 1

theorem genusCharClassGroup_eq_prod_gChar (hD_neg : D < 0) (hfund : Int.IsFundamentalDiscr D)
    {S : Finset ℤ} (hS : S ⊆ primeDiscrsOf hfund)
    (W : letI : Fact (¬ IsSquare (D : ℚ)) := ⟨QuadFieldConj.not_isSquare_rat_of_neg hD_neg⟩
      ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    letI : Fact (¬ IsSquare (D : ℚ)) := ⟨QuadFieldConj.not_isSquare_rat_of_neg hD_neg⟩
    (genusCharClassGroup hD_neg hfund hS W : ℂ) = ∏ P ∈ S, gChar hD_neg hfund W P := by
  have : Fact (¬ IsSquare (D : ℚ)) := ⟨QuadFieldConj.not_isSquare_rat_of_neg hD_neg⟩
  rw [genusCharClassGroup_eq_prod_singleton hD_neg hfund hS,
    GrossGenusTheory.monoidHom_prod_apply, Units.coe_prod, Int.cast_prod,
    ← Finset.prod_coe_sort S]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  simp only [gChar, dif_pos (hS P.2)]

theorem gChar_mul_self (hD_neg : D < 0) (hfund : Int.IsFundamentalDiscr D)
    (W : letI : Fact (¬ IsSquare (D : ℚ)) := ⟨QuadFieldConj.not_isSquare_rat_of_neg hD_neg⟩
      ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (P : ℤ) :
    gChar hD_neg hfund W P * gChar hD_neg hfund W P = 1 := by
  unfold gChar
  split_ifs
  · rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  · ring

theorem gChar_inv (hD_neg : D < 0) (hfund : Int.IsFundamentalDiscr D)
    (W : letI : Fact (¬ IsSquare (D : ℚ)) := ⟨QuadFieldConj.not_isSquare_rat_of_neg hD_neg⟩
      ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (P : ℤ) :
    gChar hD_neg hfund W⁻¹ P = gChar hD_neg hfund W P := by
  unfold gChar
  split_ifs
  · rw [map_inv, Int.units_inv_eq_self]
  · rfl

/-- **The product formula** `∏_{P ∈ P(D)} χ_P(W) = 1`. -/
theorem prod_gChar_eq_one (hD_neg : D < 0) (hfund : Int.IsFundamentalDiscr D)
    (W : letI : Fact (¬ IsSquare (D : ℚ)) := ⟨QuadFieldConj.not_isSquare_rat_of_neg hD_neg⟩
      ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    ∏ P ∈ primeDiscrsOf hfund, gChar hD_neg hfund W P = 1 := by
  have : Fact (¬ IsSquare (D : ℚ)) := ⟨QuadFieldConj.not_isSquare_rat_of_neg hD_neg⟩
  have h := prod_genusCharClassGroup_singleton_eq_one hD_neg hfund W
  rw [← Finset.prod_coe_sort (primeDiscrsOf hfund)]
  have e : ∀ P : ↥(primeDiscrsOf hfund), gChar hD_neg hfund W P =
      ((genusCharClassGroup hD_neg hfund (Finset.singleton_subset_iff.mpr P.property) W : ℤ) : ℂ) :=
    fun P ↦ by simp only [gChar, dif_pos P.2]
  rw [Finset.prod_congr rfl fun P _ ↦ e P]
  have h' := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℂ)) h
  simp only [Units.coe_prod, Int.cast_prod, Units.val_one, Int.cast_one] at h'
  exact h'

theorem prod_gChar_compl (hD_neg : D < 0) (hfund : Int.IsFundamentalDiscr D)
    (W : letI : Fact (¬ IsSquare (D : ℚ)) := ⟨QuadFieldConj.not_isSquare_rat_of_neg hD_neg⟩
      ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) {S : Finset ℤ}
    (hS : S ⊆ primeDiscrsOf hfund) :
    ∏ P ∈ S, gChar hD_neg hfund W P = ∏ P ∈ primeDiscrsOf hfund \ S, gChar hD_neg hfund W P := by
  have h1 := prod_gChar_eq_one hD_neg hfund W
  rw [← Finset.prod_sdiff hS] at h1
  have h2 : (∏ P ∈ S, gChar hD_neg hfund W P) * ∏ P ∈ S, gChar hD_neg hfund W P = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun P _ ↦ gChar_mul_self hD_neg hfund W P
  linear_combination (∏ P ∈ primeDiscrsOf hfund \ S, gChar hD_neg hfund W P) * h2 -
    (∏ P ∈ S, gChar hD_neg hfund W P) * h1

/-- `rGenus` of a splitting of `D`, non-dependently. -/
theorem rGenus_eq_rSet (hfund : Int.IsFundamentalDiscr D) {S : Finset ℤ}
    (hS : S ⊆ primeDiscrsOf hfund) (k : ℕ) :
    letI : NeZero (∏ P ∈ S, P).natAbs :=
      neZero_natAbs_of_isFundamentalDiscr (isFundamentalDiscr_prod_subset hfund hS)
    letI : NeZero (∏ Q ∈ primeDiscrsOf hfund \ S, Q).natAbs := neZero_natAbs_of_isFundamentalDiscr
      (isFundamentalDiscr_prod_subset hfund Finset.sdiff_subset)
    rGenus (∏ P ∈ S, P) (∏ Q ∈ primeDiscrsOf hfund \ S, Q)
        (isFundamentalDiscr_prod_subset hfund hS)
        (isFundamentalDiscr_prod_subset hfund Finset.sdiff_subset) k =
      rSet S (primeDiscrsOf hfund \ S) k := by
  simp only [rGenus, rSet]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have h1 := chiPrime_prod_eq_chiD hfund hS (d : ℤ)
  have h2 := chiPrime_prod_eq_chiD hfund (Finset.sdiff_subset (s := primeDiscrsOf hfund) (t := S))
    ((k / d : ℕ) : ℤ)
  simp only [Int.cast_natCast] at h1 h2
  rw [chiSet, chiSet, h1, h2]

/-- **The genus pair sum without dependent types.** -/
theorem genusPairSum_eq (hD_neg : D < 0) (hfund : Int.IsFundamentalDiscr D)
    (W : letI : Fact (¬ IsSquare (D : ℚ)) := ⟨QuadFieldConj.not_isSquare_rat_of_neg hD_neg⟩
      ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (k₁ k₂ : ℕ) :
    genusPairSum hD_neg hfund W k₁ k₂ = ∑ S ∈ (primeDiscrsOf hfund).powerset,
      (∏ P ∈ S, gChar hD_neg hfund W P) * rSet S (primeDiscrsOf hfund \ S) k₁ *
        rSet S (primeDiscrsOf hfund \ S) k₂ := by
  unfold genusPairSum
  refine Finset.sum_congr rfl fun S hS' ↦ ?_
  have hS := Finset.mem_powerset.mp hS'
  rw [dif_pos hS]
  simp only
  rw [genusCharClassGroup_eq_prod_gChar hD_neg hfund hS, rGenus_eq_rSet hfund hS,
    rGenus_eq_rSet hfund hS]

/-- **The term of `S` equals the term of its complement.** -/
theorem pairTerm_compl (hD_neg : D < 0) (hfund : Int.IsFundamentalDiscr D)
    (W : letI : Fact (¬ IsSquare (D : ℚ)) := ⟨QuadFieldConj.not_isSquare_rat_of_neg hD_neg⟩
      ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (k₁ k₂ : ℕ) {S : Finset ℤ}
    (hS : S ⊆ primeDiscrsOf hfund) :
    (∏ P ∈ S, gChar hD_neg hfund W P) * rSet S (primeDiscrsOf hfund \ S) k₁ *
        rSet S (primeDiscrsOf hfund \ S) k₂ =
      (∏ P ∈ primeDiscrsOf hfund \ S, gChar hD_neg hfund W P) *
        rSet (primeDiscrsOf hfund \ S) (primeDiscrsOf hfund \ (primeDiscrsOf hfund \ S)) k₁ *
        rSet (primeDiscrsOf hfund \ S) (primeDiscrsOf hfund \ (primeDiscrsOf hfund \ S)) k₂ := by
  rw [Finset.sdiff_sdiff_eq_self hS, prod_gChar_compl hD_neg hfund W hS, rSet_comm S,
    rSet_comm S]

end PairSum

/-! ## The odd part -/

section Odd

/-- The term of `S ⊆ P(Do)`: `χ_S(−L)·r̃_S(n₁)·r̃_S(n₂)`. -/
noncomputable def oddTerm (P₀ : Finset ℤ) (L : ℕ) (w : ℕ → ℂ) (n₁ n₂ : ℕ) (S : Finset ℤ) : ℂ :=
  chiSet S (-(L : ℤ)) * rTw S (P₀ \ S) w n₁ * rTw S (P₀ \ S) w n₂

/-- Moving `P` with `p ∤ n` from the codivisor side to the divisor side multiplies `r̃` by
`χ_P(n)`. -/
theorem rTw_insert {Do : ℤ} (hDo : Int.IsFundamentalDiscr Do) (hodd : Odd Do) {S : Finset ℤ}
    {P : ℤ} (hP : P ∈ primeDiscrsOf hDo) (hPS : P ∉ S)
    (w : ℕ → ℂ) {n : ℕ} (hn : ¬ primeOfPrimeDiscr P ∣ n) :
    rTw (insert P S) (primeDiscrsOf hDo \ insert P S) w n =
      chiPrime P n * rTw S (primeDiscrsOf hDo \ S) w n := by
  have hp2 := primeOfPrimeDiscr_ne_two_of_odd hDo hodd hP
  have hcompl : primeDiscrsOf hDo \ S = insert P (primeDiscrsOf hDo \ insert P S) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hxS⟩
      by_cases hxP : x = P
      · exact Or.inl hxP
      · exact Or.inr ⟨hx, by tauto⟩
    · rintro (rfl | ⟨hx, hxS⟩)
      · exact ⟨hP, hPS⟩
      · exact ⟨hx, by tauto⟩
  have hPnot : P ∉ primeDiscrsOf hDo \ insert P S := by simp
  unfold rTw
  rw [hcompl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdn := Nat.dvd_of_mem_divisors hd
  have hn0 := (Nat.mem_divisors.mp hd).2
  rw [chiSet_insert hPS, chiSet_insert hPnot]
  have hsplit : chiPrime P (n : ℤ) = chiPrime P (d : ℤ) * chiPrime P ((n / d : ℕ) : ℤ) := by
    rw [← chiPrime_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hdn]
  have hsq : chiPrime P ((n / d : ℕ) : ℤ) * chiPrime P ((n / d : ℕ) : ℤ) = 1 := by
    refine chiPrime_sq_eq_one hDo hP hp2 fun h ↦ hn ?_
    have h' : primeOfPrimeDiscr P ∣ n / d := by exact_mod_cast h
    exact h'.trans (Nat.div_dvd_of_dvd hdn)
  rw [hsplit]
  linear_combination (-(chiPrime P ↑d * chiSet S ↑d *
    (chiSet (primeDiscrsOf hDo \ insert P S) ↑(n / d) * w (n / d)))) * hsq

/-- **Moving a prime `p ∤ n₁` of `Do` does not change the term**, since `χ_p(−L n₁ n₂) = 1` for
`n₁ + L n₂ ≡ 0 (mod p)`. -/
theorem oddTerm_insert {Do : ℤ} (hDo : Int.IsFundamentalDiscr Do) (hodd : Odd Do) {L m n₁ n₂ : ℕ}
    (hsum : (n₁ + L * n₂ : ℤ) = m * Do) (w : ℕ → ℂ) {S : Finset ℤ}
    {P : ℤ} (hP : P ∈ primeDiscrsOf hDo) (hPS : P ∉ S)
    (hn₁ : ¬ primeOfPrimeDiscr P ∣ n₁) :
    oddTerm (primeDiscrsOf hDo) L w n₁ n₂ (insert P S) =
      oddTerm (primeDiscrsOf hDo) L w n₁ n₂ S := by
  have hp2 := primeOfPrimeDiscr_ne_two_of_odd hDo hodd hP
  have hp := primeOfPrimeDiscr_prime (isPrimeDiscriminant_of_mem_primeDiscrsOf hDo hP)
  have : NeZero Do.natAbs := neZero_natAbs_of_isFundamentalDiscr hDo
  have hPabs : P.natAbs = primeOfPrimeDiscr P :=
    GrossGenusTheory.odd_primeDiscr_natAbs hDo hP hp2
  have hPDo : (primeOfPrimeDiscr P : ℤ) ∣ Do := by
    rw [← hPabs]
    exact Int.natAbs_dvd.mpr (GrossGenusTheory.dvd_of_mem_primeDiscrsOf hDo hP)
  have hn₂ : ¬ primeOfPrimeDiscr P ∣ n₂ := by
    intro h
    apply hn₁
    have h1 : (primeOfPrimeDiscr P : ℤ) ∣ (n₁ : ℤ) := by
      have e : (n₁ : ℤ) = m * Do - L * n₂ := by linarith
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right hPDo _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr h) _)
    exact_mod_cast h1
  have hval : chiPrime P (-(L : ℤ)) * chiPrime P n₁ * chiPrime P n₂ = 1 := by
    rw [← chiPrime_mul, ← chiPrime_mul]
    have hc : chiPrime P (-(L : ℤ) * n₁ * n₂) = chiPrime P ((n₁ : ℤ) * n₁) := by
      apply chiPrime_congr
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub, hPabs]
      have e : (n₁ : ℤ) * n₁ - -(L : ℤ) * n₁ * n₂ = n₁ * (m * Do) := by rw [← hsum]; ring
      rw [e]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hPDo _) _
    rw [hc, chiPrime_mul]
    exact chiPrime_sq_eq_one hDo hP hp2 (by exact_mod_cast hn₁)
  unfold oddTerm
  rw [chiSet_insert hPS, rTw_insert hDo hodd hP hPS w hn₁, rTw_insert hDo hodd hP hPS w hn₂]
  linear_combination (chiSet S (-(L : ℤ)) * rTw S (primeDiscrsOf hDo \ S) w n₁ *
    rTw S (primeDiscrsOf hDo \ S) w n₂) * hval

/-- **(Q3)**: the sum over `S ⊆ P(Do)` is `2^{|T'|}` times the sum over the `S` whose primes divide
`n₁`. -/
theorem sum_oddTerm_eq {Do : ℤ} (hDo : Int.IsFundamentalDiscr Do) (hodd : Odd Do)
    {L m n₁ n₂ : ℕ} (hsum : (n₁ + L * n₂ : ℤ) = m * Do) (w : ℕ → ℂ) :
    ∑ S ∈ (primeDiscrsOf hDo).powerset, oddTerm (primeDiscrsOf hDo) L w n₁ n₂ S =
      2 ^ cardT' hDo n₁ * ∑ S ∈ ((primeDiscrsOf hDo).filter
        (fun P ↦ primeOfPrimeDiscr P ∣ n₁)).powerset, oddTerm (primeDiscrsOf hDo) L w n₁ n₂ S := by
  classical
  rw [sum_powerset_eq_two_pow_mul _ (fun P ↦ primeOfPrimeDiscr P ∣ n₁)]
  · rfl
  · intro S _ P hP hq hPS
    exact oddTerm_insert hDo hodd hsum w hP hPS hq

/-- `genusTermTw` without dependent types. -/
theorem genusTermTw_eq {Do : ℤ} [NeZero Do.natAbs] (hDo : Int.IsFundamentalDiscr Do) (L : ℕ)
    (w : ℕ → ℂ) (n₁ n₂ : ℕ) :
    genusTermTw L hDo w n₁ n₂ = ∑ S ∈ ((primeDiscrsOf hDo).filter
      (fun P ↦ primeOfPrimeDiscr P ∣ n₁)).powerset, oddTerm (primeDiscrsOf hDo) L w n₁ n₂ S := by
  classical
  unfold genusTermTw
  have hpow : (primeDiscrsOf hDo).powerset.filter (fun S ↦ ∀ P ∈ S, primeOfPrimeDiscr P ∣ n₁) =
      ((primeDiscrsOf hDo).filter (fun P ↦ primeOfPrimeDiscr P ∣ n₁)).powerset := by
    ext S
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      exact Finset.mem_filter.mpr ⟨h1 hx, h2 x hx⟩
    · intro h
      exact ⟨h.trans (Finset.filter_subset _ _), fun x hx ↦ (Finset.mem_filter.mp (h hx)).2⟩
  rw [hpow]
  refine Finset.sum_congr rfl fun S hS' ↦ ?_
  have hS : S ⊆ primeDiscrsOf hDo :=
    (Finset.mem_powerset.mp hS').trans (Finset.filter_subset _ _)
  rw [dif_pos hS]
  simp only [oddTerm, rGenusTw, rTw]
  have hL := chiPrime_prod_eq_chiD hDo hS (-(L : ℤ))
  rw [← hL]
  have hr : ∀ d : ℕ, ∏ P ∈ S, chiPrime P (d : ℤ) = chiD (isFundamentalDiscr_prod_subset hDo hS)
      ((d : ℕ) : ZMod (∏ P ∈ S, P).natAbs) := fun d ↦ by
    have h1 := chiPrime_prod_eq_chiD hDo hS (d : ℤ)
    simp only [Int.cast_natCast] at h1
    exact h1
  have hr' : ∀ e : ℕ, ∏ P ∈ primeDiscrsOf hDo \ S, chiPrime P (e : ℤ) =
      chiD (isFundamentalDiscr_prod_subset hDo (Finset.sdiff_subset (s := primeDiscrsOf hDo) (t := S)))
      ((e : ℕ) : ZMod (∏ P ∈ primeDiscrsOf hDo \ S, P).natAbs) := fun e ↦ by
    have h2 := chiPrime_prod_eq_chiD hDo (Finset.sdiff_subset (s := primeDiscrsOf hDo) (t := S))
      (e : ℤ)
    simp only [Int.cast_natCast] at h2
    exact h2
  simp only [chiSet, hr, hr']

end Odd

/-! ## `GenusArith` -/

section Main

/-- **`GenusArith` for every splitting `D = E·Do`** with `E` an even prime discriminant, `Do`
odd, `c·L = 32`, `c = 2^j`, and the weight `w = χ_E`. -/
theorem genusArith_of_split {c L Do j : ℕ} {D E : ℤ} (hD_neg : D < 0)
    (hfund : Int.IsFundamentalDiscr D) (hDo : Int.IsFundamentalDiscr (Do : ℤ))
    (hE : IsEvenPrimeDiscriminant E) (hodd : Odd (Do : ℤ)) (hDE : D = E * Do)
    (hc : c = 2 ^ j) (hcL : c * L = 32) (w : ℕ → ℂ) (hw : ∀ k : ℕ, w k = chiPrime E k) :
    GenusArith c L Do w hD_neg hfund hDo := by
  classical
  have : Fact (¬ IsSquare (D : ℚ)) := ⟨QuadFieldConj.not_isSquare_rat_of_neg hD_neg⟩
  have : NeZero (Do : ℤ).natAbs := neZero_natAbs_of_isFundamentalDiscr hDo
  intro W hW m n₁ n₂ _ _ hsum
  set P₀ := primeDiscrsOf hDo with hP₀
  have hins := primeDiscrsOf_eq_insert hfund hDo hE hodd hDE
  have hEnot : E ∉ P₀ := by
    intro h
    exact not_two_dvd_of_mem_odd hDo hodd h (two_dvd_of_isEvenPrimeDiscriminant hE)
  have hw' : w = fun k : ℕ ↦ chiPrime E k := funext hw
  -- the sum over `P(D)` is twice the sum over `P(Do)`
  set F : Finset ℤ → ℂ := fun S ↦ (∏ P ∈ S, gChar hD_neg hfund W⁻¹ P) *
    rSet S (primeDiscrsOf hfund \ S) (c * n₁) * rSet S (primeDiscrsOf hfund \ S) (32 * n₂)
    with hF
  have hsum2 : genusPairSum hD_neg hfund W⁻¹ (c * n₁) (32 * n₂) =
      2 * ∑ S ∈ P₀.powerset, F S := by
    rw [genusPairSum_eq]
    change ∑ S ∈ (primeDiscrsOf hfund).powerset, F S = _
    rw [hins, Finset.sum_powerset_insert hEnot]
    have hcompl : ∀ S ∈ P₀.powerset, F (insert E S) = F (P₀ \ S) := by
      intro S hS'
      have hS := Finset.mem_powerset.mp hS'
      have hsub : insert E S ⊆ primeDiscrsOf hfund := by
        rw [hins]; exact Finset.insert_subset_insert E hS
      have h1 := pairTerm_compl hD_neg hfund W⁻¹ (c * n₁) (32 * n₂) hsub
      have e : primeDiscrsOf hfund \ insert E S = P₀ \ S := by
        rw [hins]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨hx | hx, hxS⟩
          · exact absurd (Or.inl hx) hxS
          · exact ⟨hx, fun h ↦ hxS (Or.inr h)⟩
        · rintro ⟨hx, hxS⟩
          refine ⟨Or.inr hx, ?_⟩
          rintro (rfl | h)
          · exact hEnot hx
          · exact hxS h
      rw [e] at h1
      simp only [hF]
      rw [e]
      exact h1
    rw [Finset.sum_congr rfl hcompl]
    have hinv : ∑ S ∈ P₀.powerset, F (P₀ \ S) = ∑ S ∈ P₀.powerset, F S := by
      refine Finset.sum_nbij' (fun S ↦ P₀ \ S) (fun S ↦ P₀ \ S) ?_ ?_ ?_ ?_ ?_
      · intro S _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
      · intro S _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
      · intro S hS; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)
      · intro S hS; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)
      · intro S _; rfl
    rw [hinv]
    ring
  -- the term of `S ⊆ P(Do)`
  have hterm : ∀ S ∈ P₀.powerset, F S = oddTerm P₀ L w n₁ n₂ S := by
    intro S hS'
    have hS := Finset.mem_powerset.mp hS'
    have hES : E ∉ S := fun h ↦ hEnot (hS h)
    have hc' : primeDiscrsOf hfund \ S = insert E (P₀ \ S) := by
      rw [hins]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hxS⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hxS⟩
      · rintro (rfl | ⟨hx, hxS⟩)
        · exact ⟨Or.inl rfl, hES⟩
        · exact ⟨Or.inr hx, hxS⟩
    have hEP : E ∉ P₀ \ S := fun h ↦ hEnot (Finset.mem_sdiff.mp h).1
    have hg : ∏ P ∈ S, gChar hD_neg hfund W⁻¹ P = chiSet S (-1) := by
      refine Finset.prod_congr rfl fun P hP ↦ ?_
      have hPD : P ∈ primeDiscrsOf hfund := by rw [hins]; exact Finset.mem_insert_of_mem (hS hP)
      have hp2 := primeOfPrimeDiscr_ne_two_of_odd hDo hodd (hS hP)
      have h1 := hW P hPD hp2
      simp only at h1
      have hPd := isPrimeDiscriminant_of_mem_primeDiscrsOf hfund hPD
      rw [gChar_inv, gChar, dif_pos hPD, h1, chiPrime, dif_pos hPd]
      push_cast
      rfl
    simp only [hF]
    rw [hg, hc', hc, rSet_insert_two_pow hE hEP,
      show 32 * n₂ = 2 ^ 5 * n₂ by norm_num, rSet_insert_two_pow hE hEP, ← hw']
    unfold oddTerm
    have hsq := chiSet_sq_two_pow hDo hodd hS j
    have hmul : chiSet S (-1) * chiSet S ((2 ^ j : ℕ) : ℤ) * chiSet S ((2 ^ 5 : ℕ) : ℤ) =
        chiSet S (-(L : ℤ)) * (chiSet S ((2 ^ j : ℕ) : ℤ) * chiSet S ((2 ^ j : ℕ) : ℤ)) := by
      rw [← chiSet_mul, ← chiSet_mul, ← chiSet_mul, ← chiSet_mul]
      congr 1
      have : ((2 ^ j : ℕ) : ℤ) * L = 32 := by rw [← hc]; exact_mod_cast hcL
      push_cast at this ⊢
      linear_combination (2 : ℤ) ^ j * this
    rw [hsq, mul_one] at hmul
    linear_combination (rTw S (P₀ \ S) w n₁ * rTw S (P₀ \ S) w n₂) * hmul
  have hsumZ : ((n₁ : ℤ) + L * n₂) = m * (Do : ℤ) := by exact_mod_cast hsum
  rw [hsum2, Finset.sum_congr rfl hterm, sum_oddTerm_eq hDo hodd hsumZ w, genusTermTw_eq hDo L w]
  ring

/-- **`GenusArith` for Tunnell's class `n ≡ 1 (mod 8)`** (`D = −4n`, `c = 4`, `L = 8`,
`w = χ₋₄`). -/
theorem genusArith_S {n : ℕ} (hn : n % 8 = 1) (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ)))
    (hDo : Int.IsFundamentalDiscr (n : ℤ)) :
    GenusArith 4 8 n (fun k ↦ (TauTrack.CentralValue32.chi4Int k : ℂ)) (by omega) hD_fund hDo := by
  have hE : IsEvenPrimeDiscriminant (-4) := isEvenPrimeDiscriminant_iff.mpr (Or.inl rfl)
  refine genusArith_of_split (j := 2) (E := -4) _ hD_fund hDo hE ?_ (by ring) (by norm_num)
    (by norm_num) _ ?_
  · exact Int.odd_iff.mpr (by omega)
  · intro k
    have hP : IsPrimeDiscriminant (-4) := isPrimeDiscriminant_iff.mpr (Or.inl hE)
    rw [chiPrime, dif_pos hP, ← TauTrack.CentralValue32.chiD_neg_four_natCast k]
    push_cast
    rfl

/-- **`GenusArith` for Tunnell's class `n = 2m`, `m ≡ 1 (mod 4)`** (`D = −8m`, `c = 8`, `L = 4`,
`w = χ₋₈`). -/
theorem genusArith_U {m : ℕ} (hm : m % 4 = 1) (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ)))
    (hDo : Int.IsFundamentalDiscr (m : ℤ)) :
    GenusArith 8 4 m (fun j ↦ (TauTrack.CentralValue32.chi8Int j : ℂ)) (by omega) hD_fund hDo := by
  have hE : IsEvenPrimeDiscriminant (-8) := isEvenPrimeDiscriminant_iff.mpr (Or.inr (Or.inr rfl))
  refine genusArith_of_split (j := 3) (E := -8) _ hD_fund hDo hE ?_ (by ring) (by norm_num)
    (by norm_num) _ ?_
  · exact Int.odd_iff.mpr (by omega)
  · intro k
    have hP : IsPrimeDiscriminant (-8) := isPrimeDiscriminant_iff.mpr (Or.inl hE)
    rw [chiPrime, dif_pos hP, ← TauTrack.CentralValue32.chiD_neg_eight_natCast k]
    push_cast
    rfl

end Main

end TauTrack.GrossZagier.TunnellClasses
