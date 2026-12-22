
import TauTrack.GrossZagier.TunnellClassesHurwitz
import TauTrack.S73.HurwitzCount


/-!
For pure `α, β` of norm `N` in the Hurwitz order `𝒪` and `b ∈ 𝒪` put `y₊ = αb + bβ`,
`y₋ = αb − bβ`. Then `nrd y₊ + nrd y₋ = 4N·nrd b` (`nrd_add_nrd_sub`), so the count
`hurwitzCount N m` of `TunnellClassesHurwitz` splits by the value of `nrd y₋ = 32j`:

* `fineSet α β k₊ k₋`, `fineCount N k₊ k₋`: the `b ∈ 𝒪` with `nrd y₊ = k₊`, `nrd y₋ = k₋`, and
  their number summed over the pairs `(α, β)` of vectors of norm `N`;
* `hurwitzCount_eq_sum_fineCount`: `hurwitzCount N m = Σ_j fineCount N (4Nm − 32j) (32j)`;
* `fineCount_swap`: `fineCount N k₊ k₋ = fineCount N k₋ k₊` (replace `β` by `−β`);
* `hurwitzCount_of_fine`: with `4N = c·D_o`, `c·L = 32`, the count is
  `576·(c₀·r(m) + [L ∣ m]·c₀·r(m/L) + Σ_{n₁ + L n₂ = m D_o} g(n₁, n₂))` as soon as
  the boundary counts are `fineCount N (4Nm) 0 = 576·c₀·r(m)` and the interior counts are
  `fineCount N (c n₁) (32 n₂) = 576·g(n₁, n₂)`.

This is the shape of formula (F) of `TunnellClassesOddTrace` (`oddTraceRHS`): the boundary terms
are the `b` with `αb = ±bβ`, the interior terms the pairs `(y₊, y₋)` of nonzero intertwiners.
-/

open Quaternion Matrix

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions
  TauTrack.S73.HurwitzEmbeddings TauTrack.S73.HurwitzClassOne
  TauTrack.GrossZagier.GrossHeightTunnell

/-- The `b ∈ 𝒪` with `nrd(αb + bβ) = k₊` and `nrd(αb − bβ) = k₋`. -/
def fineSet (α β : B2) (kp km : ℕ) : Set B2 :=
  {b | b ∈ hurwitz ∧ nrd (α * b + b * β) = kp ∧ nrd (α * b - b * β) = km}

/-- The number of triples `(α, β, b)`, `α, β` pure of norm `N` and `b ∈ 𝒪`, with
`nrd(αb + bβ) = k₊` and `nrd(αb − bβ) = k₋`. -/
noncomputable def fineCount (N kp km : ℕ) : ℕ :=
  ∑ a ∈ vec3 N, ∑ c ∈ vec3 N,
    (fineSet (pureQ a.1 a.2.1 a.2.2) (pureQ c.1 c.2.1 c.2.2) kp km).ncard

/-- **`nrd(αb + bβ) + nrd(αb − bβ) = 4N·nrd b`** for pure `α, β` of norm `N`. -/
theorem nrd_add_nrd_sub {N : ℕ} {a c : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N) (hc : c ∈ vec3 N) (b : B2) :
    nrd (pureQ a.1 a.2.1 a.2.2 * b + b * pureQ c.1 c.2.1 c.2.2) +
      nrd (pureQ a.1 a.2.1 a.2.2 * b - b * pureQ c.1 c.2.1 c.2.2) = 4 * N * nrd b := by
  rw [mem_vec3] at ha hc
  have ha' : ((a.1 : ℚ)) ^ 2 + (a.2.1 : ℚ) ^ 2 + (a.2.2 : ℚ) ^ 2 = N := by exact_mod_cast ha
  have hc' : ((c.1 : ℚ)) ^ 2 + (c.2.1 : ℚ) ^ 2 + (c.2.2 : ℚ) ^ 2 = N := by exact_mod_cast hc
  simp only [nrd, pureQ, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
    QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, QuaternionAlgebra.re_sub,
    QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
    QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul]
  linear_combination (2 * (b.re ^ 2 + b.imI ^ 2 + b.imJ ^ 2 + b.imK ^ 2)) * ha' +
    (2 * (b.re ^ 2 + b.imI ^ 2 + b.imJ ^ 2 + b.imK ^ 2)) * hc'

/-- **The count for one pair splits by the norm of `y₋`.** -/
theorem ncard_commSet_eq_sum {N : ℕ} (hN : 0 < N) {a c : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N)
    (hc : c ∈ vec3 N) (m : ℕ) :
    (commSet (pureQ a.1 a.2.1 a.2.2) (pureQ c.1 c.2.1 c.2.2) m).ncard =
      ∑ j ∈ Finset.range (N * m / 8 + 1),
        (fineSet (pureQ a.1 a.2.1 a.2.2) (pureQ c.1 c.2.1 c.2.2) (4 * N * m - 32 * j)
          (32 * j)).ncard := by
  classical
  set α := pureQ a.1 a.2.1 a.2.2 with hα
  set β := pureQ c.1 c.2.1 c.2.2 with hβ
  have hN' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hfin : (commSet α β m).Finite :=
    (TauTrack.S73.HurwitzCount.finite_nrd_eq (m : ℤ)).subset fun b hb ↦
      ⟨hb.1, by rw [hb.2.1]; norm_cast⟩
  have key : ∀ b, b ∈ commSet α β m → ∀ j : ℕ,
      (nrd (α * b - b * β) = ((32 * j : ℕ) : ℚ) ↔ ⌊nrd (α * b - b * β) / 32⌋₊ = j) := by
    intro b hb j
    obtain ⟨k, hk⟩ := hb.2.2
    have hk0 : 0 ≤ k := by
      have := nrd_nonneg (α * b - b * β)
      rw [hk] at this
      have : (0 : ℚ) ≤ k := by linarith
      exact_mod_cast this
    obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    have hfl : ⌊nrd (α * b - b * β) / 32⌋₊ = k' := by
      rw [hk]
      have : (32 * ((k' : ℤ) : ℚ)) / 32 = (k' : ℚ) := by push_cast; ring
      rw [this, Nat.floor_natCast]
    rw [hfl, hk]
    push_cast
    constructor
    · intro h
      have : (k' : ℚ) = j := by linarith
      exact_mod_cast this
    · rintro rfl; rfl
  have hset : ∀ j ∈ Finset.range (N * m / 8 + 1),
      (fineSet α β (4 * N * m - 32 * j) (32 * j)) =
        ↑(hfin.toFinset.filter fun b ↦ ⌊nrd (α * b - b * β) / 32⌋₊ = j) := by
    intro j hj
    have hj' : 32 * j ≤ 4 * N * m := by
      have := Finset.mem_range.mp hj
      have h8 : 8 * j ≤ N * m := by
        have := Nat.div_mul_le_self (N * m) 8
        omega
      nlinarith
    ext b
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hb, h1, h2⟩
      have h := nrd_add_nrd_sub ha hc b
      rw [← hα, ← hβ, h1, h2] at h
      have hm : nrd b = m := by
        have h' : ((4 * N * m - 32 * j : ℕ) : ℚ) + ((32 * j : ℕ) : ℚ) = 4 * N * m := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hj']; push_cast; ring
        have : 4 * (N : ℚ) * nrd b = 4 * N * m := by rw [← h, h']
        have h4 : (4 * (N : ℚ)) ≠ 0 := by positivity
        exact mul_left_cancel₀ h4 this
      have hmem : b ∈ commSet α β m := ⟨hb, hm, j, by rw [h2]; push_cast; ring⟩
      exact ⟨hmem, (key b hmem j).mp h2⟩
    · rintro ⟨hmem, hfl⟩
      have h2 := (key b hmem j).mpr hfl
      refine ⟨hmem.1, ?_, h2⟩
      have h := nrd_add_nrd_sub ha hc b
      rw [← hα, ← hβ, h2, hmem.2.1] at h
      rw [Nat.cast_sub hj']
      push_cast at h ⊢
      linarith
  rw [Set.ncard_eq_toFinset_card _ hfin,
    Finset.card_eq_sum_card_fiberwise (f := fun b ↦ ⌊nrd (α * b - b * β) / 32⌋₊)
      (t := Finset.range (N * m / 8 + 1))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hset j hj, Set.ncard_coe_finset]
  · intro b hb
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hb
    obtain ⟨k, hk⟩ := hb.2.2
    have hnn := nrd_nonneg (α * b - b * β)
    have hpp := nrd_nonneg (α * b + b * β)
    have h := nrd_add_nrd_sub ha hc b
    rw [← hα, ← hβ, hb.2.1] at h
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by norm_num)]
    have hle : nrd (α * b - b * β) / 32 ≤ ((N * m : ℕ) : ℚ) / 8 := by
      push_cast; linarith
    have h1 : (⌊nrd (α * b - b * β) / 32⌋₊ : ℚ) ≤ ((N * m : ℕ) : ℚ) / 8 :=
      (Nat.floor_le (by positivity)).trans hle
    have h2 : ((⌊nrd (α * b - b * β) / 32⌋₊ * 8 : ℕ) : ℚ) ≤ ((N * m : ℕ) : ℚ) := by
      push_cast at h1 ⊢; linarith
    exact_mod_cast h2

/-- **The count of (H) splits by the norm of `y₋ = αb − bβ`.** -/
theorem hurwitzCount_eq_sum_fineCount {N : ℕ} (hN : 0 < N) (m : ℕ) :
    hurwitzCount N m =
      ∑ j ∈ Finset.range (N * m / 8 + 1), fineCount N (4 * N * m - 32 * j) (32 * j) := by
  unfold hurwitzCount fineCount
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c hc ↦ (ncard_commSet_eq_sum hN ha hc m).symm

/-- **Replacing `β` by `−β` exchanges `y₊` and `y₋`.** -/
theorem fineCount_swap (N kp km : ℕ) : fineCount N kp km = fineCount N km kp := by
  unfold fineCount
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_nbij' (fun c ↦ (-c.1, -c.2.1, -c.2.2)) (fun c ↦ (-c.1, -c.2.1, -c.2.2))
    ?_ ?_ ?_ ?_ ?_
  · intro c hc; rw [mem_vec3] at hc ⊢; simpa using hc
  · intro c hc; rw [mem_vec3] at hc ⊢; simpa using hc
  · intro c _; simp
  · intro c _; simp
  · intro c _
    have hneg : pureQ (-c.1) (-c.2.1) (-c.2.2) = -pureQ c.1 c.2.1 c.2.2 := by
      ext <;> simp [pureQ]
    congr 1
    ext b
    simp only [fineSet, Set.mem_ofPred_eq, hneg, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
    tauto

/-- **From the fine counts to the count of (H)**, in the shape of formula (F): with
`4N = c·D_o` and `c·L = 32`, a boundary count `576·c₀·r(m)` and interior counts `576·g(n₁, n₂)`
give `576·(c₀·r(m) + [L ∣ m]·c₀·r(m/L) + Σ_{n₁ + L n₂ = m D_o} g(n₁, n₂))`. -/
theorem hurwitzCount_of_fine {N c L Do : ℕ} (hN : 0 < N) (h4 : 4 * N = c * Do)
    (hcL : c * L = 32) (hcop : Nat.Coprime L Do) (c0 : ℂ) (r : ℕ → ℂ) (g : ℕ → ℕ → ℂ)
    (hr : ∀ m, r (L * m) = r m)
    (hB : ∀ m, 0 < m → (fineCount N (4 * N * m) 0 : ℂ) = 576 * (c0 * r m))
    (hI : ∀ m n₁ n₂, 0 < n₁ → 0 < n₂ → n₁ + L * n₂ = m * Do →
      (fineCount N (c * n₁) (32 * n₂) : ℂ) = 576 * g n₁ n₂)
    {m : ℕ} (hm : 0 < m) :
    (hurwitzCount N m : ℂ) = 576 * (c0 * r m + (if L ∣ m then c0 * r (m / L) else 0) +
      ∑ n₁ ∈ (Finset.Icc 1 (m * Do - 1)).filter (fun n₁ ↦ L ∣ m * Do - n₁),
        g n₁ ((m * Do - n₁) / L)) := by
  have hc : 0 < c := Nat.pos_of_ne_zero fun h ↦ by rw [h] at hcL; omega
  have hL : 0 < L := Nat.pos_of_ne_zero fun h ↦ by rw [h] at hcL; omega
  have hDo : 0 < Do := Nat.pos_of_ne_zero fun h ↦ by rw [h] at h4; omega
  set M := m * Do with hM
  have hM0 : 0 < M := Nat.mul_pos hm hDo
  have h4M : 4 * N * m = c * M := by rw [h4, hM]; ring
  have hdiv : N * m / 8 = M / L := by
    have h1 : N * m / 8 = 4 * (N * m) / (4 * 8) := (Nat.mul_div_mul_left _ _ (by norm_num)).symm
    have h2 : 4 * (N * m) = c * M := by rw [← h4M]; ring
    rw [h1, h2, show 4 * 8 = c * L by rw [hcL], Nat.mul_div_mul_left _ _ hc]
  have hpt : ∀ j ∈ Finset.range (M / L + 1),
      (fineCount N (4 * N * m - 32 * j) (32 * j) : ℂ) =
        (if j = 0 then 576 * (c0 * r m) else 0) +
        (if 0 < j ∧ L * j = M then 576 * (c0 * r m) else 0) +
        (if 0 < j ∧ L * j < M then 576 * g (M - L * j) j else 0) := by
    intro j hj
    have hjM : L * j ≤ M := by
      have := Finset.mem_range.mp hj
      have h' : j ≤ M / L := by omega
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hL).mp h'
    have h32 : 32 * j = c * (L * j) := by rw [← hcL]; ring
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have hne : ¬ L * 0 = M := by omega
      simp [hB m hm]
    · have hj0' : j ≠ 0 := hj0.ne'
      rcases Nat.lt_or_eq_of_le hjM with hlt | heq
      · have hsub : 4 * N * m - 32 * j = c * (M - L * j) := by
          rw [h4M, h32, Nat.mul_sub]
        rw [hsub, hI m (M - L * j) j (by omega) hj0 (by omega)]
        simp [hj0', hj0, hlt, hlt.ne]
      · have hsub : 4 * N * m - 32 * j = 0 := by rw [h4M, h32, heq]; omega
        have h32' : 32 * j = 4 * N * m := by rw [h4M, h32, heq]
        rw [hsub, fineCount_swap, h32', hB m hm]
        simp [hj0', hj0, heq]
  have hdvdM : L ∣ M ↔ L ∣ m := by
    rw [hM]
    exact ⟨fun h ↦ hcop.dvd_of_dvd_mul_right h, fun h ↦ h.mul_right Do⟩
  have hsum2 : ∑ j ∈ Finset.range (M / L + 1),
      (if 0 < j ∧ L * j = M then 576 * (c0 * r m) else 0) =
        if L ∣ m then 576 * (c0 * r (m / L)) else 0 := by
    by_cases hd : L ∣ M
    · obtain ⟨q, hq⟩ := hd
      have hq0 : 0 < q := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hq; omega
      have hmL : L ∣ m := hdvdM.mp ⟨q, hq⟩
      simp only [hmL, ↓reduceIte]
      rw [Finset.sum_eq_single q]
      · have hcond : 0 < q ∧ L * q = M := ⟨hq0, hq.symm⟩
        simp only [hcond, and_self, ↓reduceIte]
        obtain ⟨t, rfl⟩ := hmL
        rw [Nat.mul_div_cancel_left _ hL, hr]
      · intro j _ hjq
        have hcond : ¬ (0 < j ∧ L * j = M) := by
          rintro ⟨-, h⟩
          exact hjq (Nat.eq_of_mul_eq_mul_left hL (h.trans hq))
        simp only [hcond, ↓reduceIte]
      · intro hq'
        exfalso
        apply hq'
        rw [Finset.mem_range, hq, Nat.mul_div_cancel_left _ hL]
        omega
    · have hmL : ¬ L ∣ m := fun h ↦ hd (hdvdM.mpr h)
      simp only [hmL, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hcond : ¬ (0 < j ∧ L * j = M) := by
        rintro ⟨-, h⟩
        exact hd ⟨j, h.symm⟩
      simp only [hcond, ↓reduceIte]
  have hsum3 : ∑ j ∈ Finset.range (M / L + 1),
      (if 0 < j ∧ L * j < M then 576 * g (M - L * j) j else 0) =
        ∑ n₁ ∈ (Finset.Icc 1 (M - 1)).filter (fun n₁ ↦ L ∣ M - n₁),
          576 * g n₁ ((M - n₁) / L) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun j ↦ M - L * j) (fun n₁ ↦ (M - n₁) / L) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      have hpos := Nat.mul_pos hL hj.2.1
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨by omega, ?_⟩
      rw [Nat.sub_sub_self (by omega)]
      exact dvd_mul_right L j
    · intro n₁ hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨h1, h2⟩, hd⟩ := hn
      have hmul : L * ((M - n₁) / L) = M - n₁ := Nat.mul_div_cancel' hd
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)),
        Nat.div_pos (Nat.le_of_dvd (by omega) hd) hL, by omega⟩
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [Nat.sub_sub_self (by omega), Nat.mul_div_cancel_left _ hL]
    · intro n₁ hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨h1, h2⟩, hd⟩ := hn
      rw [Nat.mul_div_cancel' hd]
      omega
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [Nat.sub_sub_self (by omega), Nat.mul_div_cancel_left _ hL]
  rw [hurwitzCount_eq_sum_fineCount hN m, hdiv]
  push_cast
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum2, hsum3,
    Finset.sum_ite_eq' (Finset.range (M / L + 1)) 0 fun _ ↦ 576 * (c0 * r m), ← Finset.mul_sum]
  have h0 : 0 ∈ Finset.range (M / L + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  simp only [h0, ↓reduceIte]
  split_ifs <;> ring

end TauTrack.GrossZagier.TunnellClasses
