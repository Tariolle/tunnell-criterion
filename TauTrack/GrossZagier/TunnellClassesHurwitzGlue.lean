
import TauTrack.GrossZagier.TunnellClassesHurwitzGlueFlip
import TauTrack.GrossZagier.TunnellClassesHurwitzGenusArith

set_option maxHeartbeats 1600000


/-!
The gluing count `GlueCount` of `TunnellClassesHurwitzInterior` (`docs/TUNNELL-CLASSES-1-2.md`
§11.4 item 3), for both classes, and with it Tunnell's formulas for the two classes with no named
inputs.

* `ncard_fineSet`: `b ↦ (αb + bβ, αb − bβ)` identifies the fine set with the pairs of
  intertwiners `(y₊, y₋)` with `α(y₊ + y₋) ∈ 2N·𝒪`;
* `fine_iff`: for `2N = 2^e·Do`, `Do` odd squarefree, `4^e ∣ N·k₊`, `4^e ∣ N·k₋`, `Do ∣ k₊ + k₋`,
  the condition at `2` and at the primes of `Do` dividing `k₊` holds automatically, and the
  condition is `α(y₊ + y₋) ∈ q𝒪` for the remaining primes `q`;
* `two_pow_mul_ncard`: an even split at each remaining prime (`ncard_sgn_flip`) gives the factor
  `2^{|T|}`;
* `glueCount_general`, `glueCount_S`, `glueCount_U`, and the theorems
  `tunnell_central_value_mod8_eq_1` and `tunnell_central_value_even`.

Classical sources: Tunnell (1983); Gross (1987).
-/

open Quaternion

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.S73.HurwitzEmbeddings TauTrack.S73.HurwitzClassOne

/-! ## Halving at each prime -/

section Halving

/-- **The factor `2^{|T|}`**: if, for each `p ∈ T` and each `A ⊆ T \ {p}`, the elements of `X`
satisfying `s q` for `q ∈ A` split evenly according to `s p`, then `2^{|T|}` times the number
satisfying `s q` for all `q ∈ T` is `|X|`. -/
theorem two_pow_mul_ncard {α : Type*} (X : Set α) (hX : X.Finite) (T : Finset ℕ)
    (s : ℕ → α → Prop)
    (hflip : ∀ p ∈ T, ∀ A ⊆ T.erase p,
      {x ∈ X | s p x ∧ ∀ q ∈ A, s q x}.ncard = {x ∈ X | ¬ s p x ∧ ∀ q ∈ A, s q x}.ncard) :
    2 ^ T.card * {x ∈ X | ∀ q ∈ T, s q x}.ncard = X.ncard := by
  classical
  suffices h : ∀ A ⊆ T, 2 ^ A.card * {x ∈ X | ∀ q ∈ A, s q x}.ncard = X.ncard from
    h T subset_rfl
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro _
    simp
  | insert p A hpA ih =>
    intro hT
    have hpT : p ∈ T := hT (Finset.mem_insert_self p A)
    have hAT : A ⊆ T := (Finset.subset_insert p A).trans hT
    have hA' : A ⊆ T.erase p := fun q hq ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hpA (h ▸ hq), hAT hq⟩
    have hsplit : {x ∈ X | ∀ q ∈ A, s q x}.ncard =
        {x ∈ X | s p x ∧ ∀ q ∈ A, s q x}.ncard + {x ∈ X | ¬ s p x ∧ ∀ q ∈ A, s q x}.ncard := by
      have hd : Disjoint {x ∈ X | s p x ∧ ∀ q ∈ A, s q x}
          {x ∈ X | ¬ s p x ∧ ∀ q ∈ A, s q x} :=
        Set.disjoint_left.mpr fun x h1 h2 ↦ h2.2.1 h1.2.1
      have h1 : {x ∈ X | s p x ∧ ∀ q ∈ A, s q x}.Finite := hX.subset fun x hx ↦ hx.1
      have h2 : {x ∈ X | ¬ s p x ∧ ∀ q ∈ A, s q x}.Finite := hX.subset fun x hx ↦ hx.1
      rw [← Set.ncard_union_eq hd h1 h2]
      congr 1
      ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      tauto
    have hins : {x ∈ X | ∀ q ∈ insert p A, s q x} = {x ∈ X | s p x ∧ ∀ q ∈ A, s q x} := by
      ext x
      simp
    rw [Finset.card_insert_of_notMem hpA, hins, pow_succ, ← ih hAT, hsplit,
      ← hflip p hpT A hA']
    ring

end Halving

/-! ## Sums over pairs of vectors and quadruples -/

section Quadruples

theorem homSet_finite (α β : B2) (k : ℕ) : (homSet α β k).Finite := by
  refine (TauTrack.S73.HurwitzCount.finite_nrd_eq (k : ℤ)).subset ?_
  rintro y ⟨hy, hk, -⟩
  exact ⟨hy, by rw [hk]; push_cast; rfl⟩

theorem PV_finite (N : ℕ) : (PV N).Finite := by
  refine ((vec3 N).finite_toSet.image fun a ↦ pureQ a.1 a.2.1 a.2.2).subset ?_
  rintro α ⟨a, ha, rfl⟩
  exact ⟨a, ha, rfl⟩

theorem XSet_finite (N kp km : ℕ) : (XSet N kp km).Finite := by
  have hY : ∀ k : ℕ, {y : B2 | y ∈ hurwitz ∧ nrd y = (k : ℤ)}.Finite := fun k ↦
    TauTrack.S73.HurwitzCount.finite_nrd_eq (k : ℤ)
  refine ((PV_finite N).prod ((PV_finite N).prod ((hY kp).prod (hY km)))).subset ?_
  rintro ⟨α, β, yp, ym⟩ ⟨hα, hβ, ⟨hyp, hkp, -⟩, ⟨hym, hkm, -⟩⟩
  refine ⟨hα, hβ, ⟨hyp, ?_⟩, ⟨hym, ?_⟩⟩
  · show nrd yp = ((kp : ℤ) : ℚ); rw [hkp]; push_cast; rfl
  · show nrd ym = ((km : ℤ) : ℚ); rw [hkm]; push_cast; rfl

/-- The pairs `(y₊, y₋)` over a fixed pair `(a, c)` satisfying `P`. -/
def pairSet (kp km : ℕ) (P : Q4 → Prop) (a c : ℤ × ℤ × ℤ) : Set (B2 × B2) :=
  {y | y.1 ∈ homSet (pureQ a.1 a.2.1 a.2.2) (pureQ c.1 c.2.1 c.2.2) kp ∧
    y.2 ∈ homSet (-pureQ a.1 a.2.1 a.2.2) (pureQ c.1 c.2.1 c.2.2) km ∧
    P (pureQ a.1 a.2.1 a.2.2, pureQ c.1 c.2.1 c.2.2, y.1, y.2)}

/-- **The count of quadruples as a sum over pairs `(a, c)`.** -/
theorem ncard_XSet_sep (N kp km : ℕ) (P : Q4 → Prop) :
    {x ∈ XSet N kp km | P x}.ncard =
      ∑ a ∈ vec3 N, ∑ c ∈ vec3 N, (pairSet kp km P a c).ncard := by
  set f : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → B2 × B2 → Q4 := fun i y ↦
    (pureQ i.1.1 i.1.2.1 i.1.2.2, pureQ i.2.1 i.2.2.1 i.2.2.2, y.1, y.2) with hf
  have hfinj : ∀ i, Function.Injective (f i) := by
    intro i y y' h
    simp only [hf, Prod.mk.injEq] at h
    exact Prod.ext h.2.2.1 h.2.2.2
  have hU : {x ∈ XSet N kp km | P x} =
      ⋃ i ∈ ((vec3 N ×ˢ vec3 N : Finset _) : Set _), f i '' pairSet kp km P i.1 i.2 := by
    ext ⟨α, β, yp, ym⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · rintro ⟨⟨hα, hβ, hyp, hym⟩, hP⟩
      obtain ⟨a, ha, rfl⟩ := hα
      obtain ⟨c, hc, rfl⟩ := hβ
      exact ⟨(a, c), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨ha, hc⟩), (yp, ym),
        ⟨hyp, hym, hP⟩, rfl⟩
    · rintro ⟨⟨a, c⟩, hac, ⟨yp', ym'⟩, ⟨hyp, hym, hP⟩, h⟩
      rw [Finset.mem_coe, Finset.mem_product] at hac
      simp only [hf, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨⟨⟨a, hac.1, rfl⟩, ⟨c, hac.2, rfl⟩, hyp, hym⟩, hP⟩
  have hfin : ∀ i ∈ ((vec3 N ×ˢ vec3 N : Finset _) : Set _),
      (f i '' pairSet kp km P i.1 i.2).Finite := by
    intro i _
    refine Set.Finite.image _ (((homSet_finite (pureQ i.1.1 i.1.2.1 i.1.2.2)
      (pureQ i.2.1 i.2.2.1 i.2.2.2) kp).prod (homSet_finite (-pureQ i.1.1 i.1.2.1 i.1.2.2)
      (pureQ i.2.1 i.2.2.1 i.2.2.2) km)).subset ?_)
    rintro y ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  have hdisj : ((vec3 N ×ˢ vec3 N : Finset _) : Set _).PairwiseDisjoint
      fun i ↦ f i '' pairSet kp km P i.1 i.2 := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨y, -, rfl⟩ ⟨y', -, h⟩
    simp only [hf, Prod.mk.injEq] at h
    exact hij (Prod.ext (pureQ_injective h.1.symm) (pureQ_injective h.2.1.symm))
  rw [hU, Set.Finite.ncard_biUnion (Finset.finite_toSet _) hfin hdisj, finsum_mem_coe_finset,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  exact Set.ncard_image_of_injective _ (hfinj (a, c))

theorem ncard_pairSet_true (kp km : ℕ) (a c : ℤ × ℤ × ℤ) :
    (pairSet kp km (fun _ ↦ True) a c).ncard =
      (homSet (pureQ a.1 a.2.1 a.2.2) (pureQ c.1 c.2.1 c.2.2) kp).ncard *
        (homSet (pureQ (-a).1 (-a).2.1 (-a).2.2) (pureQ c.1 c.2.1 c.2.2) km).ncard := by
  rw [← Set.ncard_prod, pureQ_neg]
  congr 1
  ext y
  simp [pairSet]

/-- **The pair count is the number of quadruples.** -/
theorem intertwinerPairCount_eq_ncard (N kp km : ℕ) :
    intertwinerPairCount N kp km = (XSet N kp km).ncard := by
  have h := ncard_XSet_sep N kp km (fun _ ↦ True)
  simp only [and_true, Set.ofPred_mem_eq] at h
  rw [h, intertwinerPairCount]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦
    (ncard_pairSet_true kp km a c).symm

end Quadruples

/-! ## The fine set as glued pairs -/

section Fine

theorem fine_key {α β b : B2} {N : ℕ} (hαα : α * α = ((-(N : ℤ) : ℤ) : ℚ) • (1 : B2)) :
    α * ((α * b + b * β) + (α * b - b * β)) = ((2 * N : ℕ) : ℚ) • (-b) := by
  rw [show (α * b + b * β) + (α * b - b * β) = α * b + α * b by abel, mul_add, ← mul_assoc,
    hαα, smul_mul_assoc, one_mul]
  push_cast
  module

/-- **The fine set is the set of glued pairs**: `b ↦ (αb + bβ, αb − bβ)`, with inverse
`(y₊, y₋) ↦ −α(y₊ + y₋)/2N`. -/
theorem ncard_fineSet {N : ℕ} (hN : 0 < N) {a c : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N)
    (hc : c ∈ vec3 N) (kp km : ℕ) :
    (fineSet (pureQ a.1 a.2.1 a.2.2) (pureQ c.1 c.2.1 c.2.2) kp km).ncard =
      (pairSet kp km (fun x ↦ HDvd (2 * N) (x.1 * (x.2.2.1 + x.2.2.2))) a c).ncard := by
  set α := pureQ a.1 a.2.1 a.2.2 with hαdef
  set β := pureQ c.1 c.2.1 c.2.2 with hβdef
  have hαPV : α ∈ PV N := ⟨a, ha, rfl⟩
  have hβPV : β ∈ PV N := ⟨c, hc, rfl⟩
  obtain ⟨hα0, -, -, hαα⟩ := PV.facts hαPV
  obtain ⟨hβ0, -, -, hββ⟩ := PV.facts hβPV
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  refine Set.ncard_congr (fun b _ ↦ (α * b + b * β, α * b - b * β)) ?_ ?_ ?_
  · rintro b ⟨hb, hkp, hkm⟩
    refine ⟨⟨hurwitz.add_mem (hurwitz.mul_mem hα0 hb) (hurwitz.mul_mem hb hβ0), hkp, ?_⟩,
      ⟨hurwitz.sub_mem (hurwitz.mul_mem hα0 hb) (hurwitz.mul_mem hb hβ0), hkm, ?_⟩, ?_⟩
    · show α * (α * b + b * β) = (α * b + b * β) * β
      rw [mul_add, add_mul, ← mul_assoc, hαα, mul_assoc b, hββ]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]
      abel
    · show -α * (α * b - b * β) = (α * b - b * β) * β
      rw [neg_mul, mul_sub, sub_mul, ← mul_assoc, hαα, mul_assoc b, hββ]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]
      abel
    · show HDvd (2 * N) (α * ((α * b + b * β) + (α * b - b * β)))
      rw [fine_key hαα]
      exact hdvd_smul_self _ (hurwitz.neg_mem hb)
  · intro b b' _ _ h
    have h1 := congrArg (fun y : B2 × B2 ↦ α * (y.1 + y.2)) h
    simp only [fine_key hαα] at h1
    have h2 : (2 * N : ℕ) ≠ (0 : ℚ) := by exact_mod_cast (by omega : 2 * N ≠ 0)
    exact neg_inj.mp (smul_right_injective B2 h2 h1)
  · rintro ⟨yp, ym⟩ ⟨⟨hyp0, hypn, hyp⟩, ⟨hym0, hymn, hym⟩, hD⟩
    have hαym : α * ym = -(ym * β) := neg_mul_eq_iff.mp hym
    set r : ℚ := ((2 * N : ℕ) : ℚ)⁻¹ with hr
    set b := -(r • (α * (yp + ym))) with hb
    have hb0 : b ∈ hurwitz := hurwitz.neg_mem hD
    have e1 : α * b = (1 / 2 : ℚ) • (yp + ym) := by
      rw [hb, mul_neg, mul_smul_comm, ← mul_assoc, hαα, smul_mul_assoc, one_mul, smul_smul,
        ← neg_smul]
      congr 1
      rw [hr]; push_cast; field_simp
    have e2 : b * β = (1 / 2 : ℚ) • (yp - ym) := by
      rw [hb, neg_mul, smul_mul_assoc, mul_add, add_mul, hyp, hαym, neg_mul, mul_assoc,
        mul_assoc, hββ]
      simp only [mul_smul_comm, mul_one]
      rw [hr]
      push_cast
      match_scalars <;> field_simp
    have hp : α * b + b * β = yp := by rw [e1, e2]; module
    have hm : α * b - b * β = ym := by rw [e1, e2]; module
    exact ⟨b, ⟨hb0, by rw [hp]; exact hypn, by rw [hm]; exact hymn⟩, by rw [hp, hm]⟩

end Fine

/-! ## Gluing at `2` and at the primes dividing both norms -/

section Glue

theorem HDvd.of_dvd {M d : ℕ} (hM : M ≠ 0) {z : B2} (h : HDvd M z) (hd : d ∣ M) : HDvd d z := by
  obtain ⟨k, rfl⟩ := hd
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hM
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hM
  unfold HDvd at *
  have : ((d : ℚ))⁻¹ • z = ((k : ℤ) : ℚ) • (((d * k : ℕ) : ℚ)⁻¹ • z) := by
    rw [smul_smul]
    congr 1
    push_cast
    field_simp
  rw [this, Int.cast_smul_eq_zsmul]
  exact hurwitz.zsmul_mem h k

theorem hdvd_prod_primes {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) {z : B2} (hz : z ∈ hurwitz)
    (h : ∀ q ∈ s, HDvd q z) : HDvd (∏ q ∈ s, q) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hdvd_one hz
  | insert q s hqs ih =>
    rw [Finset.prod_insert hqs]
    refine HDvd.mul_of_coprime ?_ (h q (Finset.mem_insert_self q s))
      (ih (fun r hr ↦ hs r (Finset.mem_insert_of_mem hr))
        (fun r hr ↦ h r (Finset.mem_insert_of_mem hr)))
    exact Nat.Coprime.prod_right fun r hr ↦
      (Nat.coprime_primes (hs q (Finset.mem_insert_self q s))
        (hs r (Finset.mem_insert_of_mem hr))).mpr fun hqr ↦ hqs (hqr ▸ hr)

theorem hdvd_of_squarefree {M : ℕ} (hM : Squarefree M) {z : B2} (hz : z ∈ hurwitz)
    (h : ∀ q ∈ M.primeFactors, HDvd q z) : HDvd M z := by
  rw [← Nat.prod_primeFactors_of_squarefree hM]
  exact hdvd_prod_primes (fun q hq ↦ Nat.prime_of_mem_primeFactors hq) hz h

/-- A prime `q` of `Do` (odd, squarefree, `2N = 2^e·Do`) is odd and `q ∥ N`. -/
theorem prime_split {N Do e q : ℕ} (hDo_sq : Squarefree Do) (hDo_odd : Odd Do)
    (hN2 : 2 * N = 2 ^ e * Do) (hq : q ∈ Do.primeFactors) :
    q ≠ 2 ∧ ∃ M : ℤ, (N : ℤ) = q * M ∧ ¬ (q : ℤ) ∣ M := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqD := Nat.dvd_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hqD
    obtain ⟨j, hj⟩ := hDo_odd
    omega
  refine ⟨hq2, ?_⟩
  obtain ⟨D', rfl⟩ := hqD
  cases e with
  | zero =>
    exfalso
    obtain ⟨j, hj⟩ := hDo_odd
    simp only [pow_zero, one_mul] at hN2
    omega
  | succ e =>
    refine ⟨2 ^ e * D', ?_, ?_⟩
    · have : N = q * (2 ^ e * D') := by
        apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
        rw [hN2, pow_succ]; ring
      rw [this]; push_cast; ring
    · intro h
      have h' : q ∣ 2 ^ e * D' := by exact_mod_cast h
      rcases (Nat.Prime.dvd_mul hqp).mp h' with h2 | h2
      · exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow h2))
      · have := hDo_sq q (mul_dvd_mul_left q h2)
        exact hqp.one_lt.ne' (Nat.isUnit_iff.mp this)

/-- Gluing at `2`: `4^e ∣ N·k±` gives `α(y₊ + y₋) ∈ 2^e𝒪`. -/
theorem hdvd_two_pow_glue {α yp ym : B2} (hα0 : α ∈ hurwitz) (hyp0 : yp ∈ hurwitz)
    (hym0 : ym ∈ hurwitz) {e N kp km : ℕ} (hαN : nrd α = N) (hkp : nrd yp = kp)
    (hkm : nrd ym = km) (h4p : 4 ^ e ∣ N * kp) (h4m : 4 ^ e ∣ N * km) :
    HDvd (2 ^ e) (α * (yp + ym)) := by
  obtain ⟨k₁, hk₁⟩ := h4p
  obtain ⟨k₂, hk₂⟩ := h4m
  rw [mul_add]
  refine HDvd.add (hdvd_two_pow_of_nrd e (hurwitz.mul_mem hα0 hyp0) (k := (k₁ : ℤ)) ?_)
    (hdvd_two_pow_of_nrd e (hurwitz.mul_mem hα0 hym0) (k := (k₂ : ℤ)) ?_)
  · rw [TauTrack.S73.QuaternionOrders.nrd_mul, hαN, hkp]
    push_cast
    exact_mod_cast hk₁
  · rw [TauTrack.S73.QuaternionOrders.nrd_mul, hαN, hkm]
    push_cast
    exact_mod_cast hk₂

/-- **The fine condition**: under `2N = 2^e·Do` (`Do` odd squarefree), `4^e ∣ N·k±` and
`Do ∣ k₊ + k₋`, `α(y₊ + y₋) ∈ 2N𝒪` iff `α(y₊ + y₋) ∈ q𝒪` for the primes `q ∣ Do` with
`q ∤ k₊`. -/
theorem fine_iff {N Do e kp km : ℕ} (hDo_sq : Squarefree Do) (hDo_odd : Odd Do)
    (hN2 : 2 * N = 2 ^ e * Do) (h4p : 4 ^ e ∣ N * kp) (h4m : 4 ^ e ∣ N * km)
    (hsum : Do ∣ kp + km) {x : Q4} (hx : x ∈ XSet N kp km) :
    HDvd (2 * N) (x.1 * (x.2.2.1 + x.2.2.2)) ↔
      ∀ q ∈ Do.primeFactors.filter (fun q ↦ ¬ q ∣ kp), sgn q x := by
  obtain ⟨α, β, yp, ym⟩ := x
  obtain ⟨hα, hβ, ⟨hyp0, hypn, hyp⟩, ⟨hym0, hymn, hym⟩⟩ := hx
  obtain ⟨hα0, hαN, -, -⟩ := PV.facts hα
  have hz : α * (yp + ym) ∈ hurwitz := hurwitz.mul_mem hα0 (hurwitz.add_mem hyp0 hym0)
  have hDo0 : Do ≠ 0 := hDo_sq.ne_zero
  have h2N0 : 2 * N ≠ 0 := by rw [hN2]; positivity
  constructor
  · intro h q hq
    have hqD := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    exact HDvd.of_dvd h2N0 h (hN2 ▸ dvd_mul_of_dvd_right hqD _)
  · intro h
    show HDvd (2 * N) (α * (yp + ym))
    rw [hN2]
    refine HDvd.mul_of_coprime (Nat.Coprime.pow_left e ((Nat.coprime_two_left).mpr hDo_odd))
      (hdvd_two_pow_glue hα0 hyp0 hym0 hαN hypn hymn h4p h4m)
      (hdvd_of_squarefree hDo_sq hz fun q hq ↦ ?_)
    by_cases hqk : q ∣ kp
    · obtain ⟨hq2, M, hNM, hqM⟩ := prime_split hDo_sq hDo_odd hN2 hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have := Fact.mk hqp
      have hqm : q ∣ km := (Nat.dvd_add_right hqk).mp ((Nat.dvd_of_mem_primeFactors hq).trans hsum)
      obtain ⟨a, ha, rfl⟩ := PV.exists_eq hα
      obtain ⟨c, hc, rfl⟩ := PV.exists_eq hβ
      have hac : a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2 = c.1 ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2 :=
        ha.trans hc.symm
      have haN : (q : ℤ) ∣ a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2 := ha ▸ ⟨M, hNM⟩
      have hN2' : ¬ (q : ℤ) ^ 2 ∣ a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2 := by
        rw [ha, hNM, pow_two]
        exact fun h ↦ hqM ((mul_dvd_mul_iff_left (by exact_mod_cast hqp.ne_zero)).mp h)
      rw [mul_add]
      refine HDvd.add (glue_dvd hq2 hac haN hN2' (ε := 1) (by norm_num) hyp0
        (by rw [hyp, Int.cast_one, one_smul]) (k := kp) (by rw [hypn, Int.cast_natCast])
        (Int.natCast_dvd_natCast.mpr hqk)) (glue_dvd hq2 hac haN hN2' (ε := -1) (by norm_num) hym0
        (by rw [neg_mul_eq_iff.mp hym, Int.cast_neg, Int.cast_one, neg_one_smul]) (k := km)
        (by rw [hymn, Int.cast_natCast]) (Int.natCast_dvd_natCast.mpr hqm))
    · exact h q (Finset.mem_filter.mpr ⟨hq, hqk⟩)

/-- **The gluing count in general form**: for `2N = 2^e·Do` with `Do` odd and squarefree,
`4^e ∣ N·k₊`, `4^e ∣ N·k₋` and `Do ∣ k₊ + k₋`,
`fineCount N k₊ k₋ · 2^{|T|} = intertwinerPairCount N k₊ k₋`, `T` the primes of `Do` not
dividing `k₊`. -/
theorem glueCount_general {N Do e kp km : ℕ} (hDo_sq : Squarefree Do) (hDo_odd : Odd Do)
    (hN2 : 2 * N = 2 ^ e * Do) (h4p : 4 ^ e ∣ N * kp) (h4m : 4 ^ e ∣ N * km)
    (hsum : Do ∣ kp + km) :
    fineCount N kp km * 2 ^ (Do.primeFactors.filter (fun q ↦ ¬ q ∣ kp)).card =
      intertwinerPairCount N kp km := by
  set T := Do.primeFactors.filter (fun q ↦ ¬ q ∣ kp) with hT
  have hN : 0 < N := by
    have : 0 < 2 ^ e * Do := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero hDo_sq.ne_zero)
    omega
  have hfine : fineCount N kp km = {x ∈ XSet N kp km | ∀ q ∈ T, sgn q x}.ncard := by
    have h1 : {x ∈ XSet N kp km | ∀ q ∈ T, sgn q x} =
        {x ∈ XSet N kp km | HDvd (2 * N) (x.1 * (x.2.2.1 + x.2.2.2))} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, (fine_iff hDo_sq hDo_odd hN2 h4p h4m hsum hx).mpr h⟩,
        fun ⟨hx, h⟩ ↦ ⟨hx, (fine_iff hDo_sq hDo_odd hN2 h4p h4m hsum hx).mp h⟩⟩
    rw [h1, ncard_XSet_sep, fineCount]
    exact Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun c hc ↦
      ncard_fineSet hN ha hc kp km
  rw [hfine, intertwinerPairCount_eq_ncard, mul_comm]
  refine two_pow_mul_ncard _ (XSet_finite N kp km) T sgn ?_
  intro p hpT A hA
  have hpD := (Finset.mem_filter.mp hpT).1
  have hpk := (Finset.mem_filter.mp hpT).2
  have hpp := Nat.prime_of_mem_primeFactors hpD
  have := Fact.mk hpp
  obtain ⟨hp2, M, hNM, hpM⟩ := prime_split hDo_sq hDo_odd hN2 hpD
  refine ncard_sgn_flip hp2 hNM hpM (fun h ↦ hpk (Int.natCast_dvd_natCast.mp h)) ?_ A ?_
  · exact_mod_cast (Nat.dvd_of_mem_primeFactors hpD).trans hsum
  · intro q hq
    have hqT := Finset.mem_of_mem_erase (hA hq)
    have hqp := Finset.ne_of_mem_erase (hA hq)
    exact (Nat.coprime_primes hpp
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqT).1)).mpr (Ne.symm hqp)

end Glue

/-! ## The two classes -/

section Classes

open TauTrack.GrossZagier.GrossHeightTunnell TauTrack.GrossZagier.RankinSelbergOne
  TauTrack.GrossZagier.GrossTraceLocal TauTrack.GrossZagier.GrossGenus TauTrack.CentralValue32
open TauTrack.Siegel.Tunnell (tunnellSeries)
open TauCeti.Real (lemniscateConstant)

theorem squarefree_of_isFundamentalDiscr_odd {Do : ℕ} (hDo : Int.IsFundamentalDiscr (Do : ℤ))
    (hodd : Odd Do) : Squarefree Do := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hxx
  by_cases hx2 : x = 2
  · subst hx2
    obtain ⟨k, hk⟩ := hxx
    obtain ⟨j, hj⟩ := hodd
    omega
  · apply (Int.isFundamentalDiscr_def.mp hDo).2.2 x hx (hx.odd_of_ne_two hx2)
    rw [pow_two]
    exact_mod_cast hxx

/-- The odd prime discriminants of an odd fundamental discriminant `Do > 0` correspond to the
primes of `Do`. -/
theorem card_filter_primeDiscrsOf {Do : ℕ} (hDo : Int.IsFundamentalDiscr (Do : ℤ))
    (hodd : Odd Do) (R : ℕ → Prop) [DecidablePred R] :
    ((primeDiscrsOf hDo).filter (fun P ↦ R (primeOfPrimeDiscr P))).card =
      (Do.primeFactors.filter R).card := by
  have hodd' : Odd (Do : ℤ) := by
    obtain ⟨j, hj⟩ := hodd
    exact ⟨j, by rw [hj]; push_cast; ring⟩
  have hDo0 : Do ≠ 0 := by
    intro h
    exact hDo.ne_zero (by rw [h]; rfl)
  have hnat : ∀ P ∈ primeDiscrsOf hDo, primeOfPrimeDiscr P = P.natAbs := fun P hP ↦ by
    rw [primeOfPrimeDiscr]
    split_ifs with h
    · exact absurd h (not_two_dvd_of_mem_odd hDo hodd' hP)
    · rfl
  refine Finset.card_bij (fun P _ ↦ primeOfPrimeDiscr P) ?_ ?_ ?_
  · intro P hP
    rw [Finset.mem_filter] at hP ⊢
    refine ⟨Nat.mem_primeFactors.mpr ⟨primeOfPrimeDiscr_prime
      (isPrimeDiscriminant_of_mem_primeDiscrsOf hDo hP.1), ?_, hDo0⟩, hP.2⟩
    rw [hnat P hP.1]
    have h1 := Int.natAbs_dvd_natAbs.mpr (GrossGenusTheory.dvd_of_mem_primeDiscrsOf hDo hP.1)
    simpa using h1
  · intro P hP Q hQ h
    rw [Finset.mem_filter] at hP hQ
    by_contra hne
    have hcop := isCoprime_of_mem_primeDiscrsOf hDo hP.1 hQ.1 hne
    have hpr := primeOfPrimeDiscr_prime (isPrimeDiscriminant_of_mem_primeDiscrsOf hDo hP.1)
    have h1 : ((primeOfPrimeDiscr P : ℕ) : ℤ) ∣ P := by
      rw [hnat P hP.1]; exact Int.natAbs_dvd.mpr dvd_rfl
    have h2 : ((primeOfPrimeDiscr P : ℕ) : ℤ) ∣ Q := by
      rw [h, hnat Q hQ.1]; exact Int.natAbs_dvd.mpr dvd_rfl
    have hu := hcop.isUnit_of_dvd' h1 h2
    rw [Int.isUnit_iff] at hu
    have := hpr.one_lt
    omega
  · intro q hq
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hq
    obtain ⟨⟨hqp, hqD, -⟩, hR⟩ := hq
    have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hqp
    have hdvd : (q : ℤ) ∣ ∏ P ∈ primeDiscrsOf hDo, P := by
      rw [primeDiscrsOf_prod]; exact_mod_cast hqD
    obtain ⟨P, hP, hqP⟩ := hqZ.exists_mem_finset_dvd hdvd
    have hpr := primeOfPrimeDiscr_prime (isPrimeDiscriminant_of_mem_primeDiscrsOf hDo hP)
    have hq' : q ∣ primeOfPrimeDiscr P := by
      rw [hnat P hP]
      have h1 := Int.natAbs_dvd_natAbs.mpr hqP
      simpa using h1
    have heq := (Nat.prime_dvd_prime_iff_eq hqp hpr).mp hq'
    exact ⟨P, Finset.mem_filter.mpr ⟨hP, heq ▸ hR⟩, heq.symm⟩

/-- **`GlueCount` in general form**: for `2N = 2^e·Do` with `Do` an odd fundamental
discriminant, `c·L = 32`, `4^e ∣ N·c` and `4^e ∣ 32N`. -/
theorem glueCount_of {N c L Do e : ℕ} (hDo : Int.IsFundamentalDiscr (Do : ℤ)) (hodd : Odd Do)
    (hN2 : 2 * N = 2 ^ e * Do) (hcL : c * L = 32) (h4p : 4 ^ e ∣ N * c)
    (h4m : 4 ^ e ∣ N * 32) : GlueCount N c L Do hDo := by
  intro m n₁ n₂ _ _ hsum
  have hsq := squarefree_of_isFundamentalDiscr_odd hDo hodd
  have h := glueCount_general (kp := c * n₁) (km := 32 * n₂) hsq hodd hN2
    (by rw [← mul_assoc]; exact dvd_mul_of_dvd_left h4p _)
    (by rw [← mul_assoc]; exact dvd_mul_of_dvd_left h4m _)
    ⟨c * m, by rw [← hcL, mul_assoc, ← mul_add, hsum]; ring⟩
  have hT : (Do.primeFactors.filter (fun q ↦ ¬ q ∣ c * n₁)).card = cardT' hDo n₁ := by
    rw [cardT', card_filter_primeDiscrsOf hDo hodd (fun q ↦ ¬ q ∣ n₁)]
    congr 1
    refine Finset.filter_congr fun q hq ↦ ?_
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := Nat.dvd_of_mem_primeFactors hq
      obtain ⟨j, hj⟩ := hodd
      omega
    have hcop : Nat.Coprime q c := by
      have h32 : Nat.Coprime q 32 := by
        rw [show (32 : ℕ) = 2 ^ 5 by norm_num]
        exact Nat.Coprime.pow_right 5 ((Nat.coprime_primes hqp Nat.prime_two).mpr hq2)
      exact h32.coprime_dvd_right ⟨L, hcL.symm⟩
    rw [hcop.dvd_mul_left]
  rw [← hT]
  exact_mod_cast h

/-- **`GlueCount` for the class `n ≡ 1 (mod 8)`.** -/
theorem glueCount_S {n : ℕ} (hn : n % 8 = 1) (hDo : Int.IsFundamentalDiscr (n : ℤ)) :
    GlueCount n 4 8 n hDo :=
  glueCount_of (e := 1) hDo ⟨n / 2, by omega⟩ (by ring) (by norm_num) (dvd_mul_left 4 n)
    (Dvd.intro (n * 8) (by ring))

/-- **`GlueCount` for the class `n = 2m`, `m ≡ 1 (mod 4)`.** -/
theorem glueCount_U {m : ℕ} (hm : m % 4 = 1) (hDo : Int.IsFundamentalDiscr (m : ℤ)) :
    GlueCount (2 * m) 8 4 m hDo :=
  glueCount_of (e := 2) hDo ⟨m / 2, by omega⟩ (by ring) (by norm_num)
    (Dvd.intro m (by ring)) (Dvd.intro (m * 4) (by ring))

/-- **Tunnell's formula for `n ≡ 1 (mod 8)`** (Tunnell 1983): for squarefree `n > 1`,
`n ≡ 1 (mod 8)`, `L(f₃₂ ⊗ χ_{−4n}, 1) = a(n)²·ϖ/(4√n)`. -/
theorem tunnell_central_value_mod8_eq_1 {n : ℕ} (hn : n % 8 = 1) (hn1 : 1 < n)
    (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ))) [NeZero (-(4 * n : ℤ)).natAbs] :
    ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      (((tunnellSeries 1).coeff n : ℤ) : ℂ) ^ 2 *
        ((lemniscateConstant / (4 * Real.sqrt (n : ℝ)) : ℝ) : ℂ) := by
  have : NeZero n := ⟨by omega⟩
  exact tunnell_central_value_mod8_eq_1_of_glue_arith hn hn1 hD_fund (glueCount_S hn _)
    (genusArith_S hn hD_fund _)

/-- **Tunnell's formula for `n = 2m`, `m ≡ 1 (mod 4)`** (Tunnell 1983): for squarefree odd
`m ≡ 1 (mod 4)`, `L(f₃₂ ⊗ χ_{−8m}, 1) = b(m)²·ϖ/(2√(2m))`. -/
theorem tunnell_central_value_even {m : ℕ} (hm : m % 4 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ))) [NeZero (-(8 * m : ℤ)).natAbs] :
    ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) 1 =
      (((tunnellSeries 2).coeff m : ℤ) : ℂ) ^ 2 *
        ((lemniscateConstant / (2 * Real.sqrt (2 * m : ℝ)) : ℝ) : ℂ) := by
  have : NeZero m := ⟨by omega⟩
  exact tunnell_central_value_even_of_glue_arith hm hD_fund (glueCount_U hm _)
    (genusArith_U hm hD_fund _)

end Classes

end TauTrack.GrossZagier.TunnellClasses
