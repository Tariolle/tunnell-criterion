
import TauTrack.GrossZagier.TunnellClassesHurwitzClasses
import TauTrack.GrossZagier.GrossGenusTheory

set_option maxHeartbeats 1600000


/-!
For `N > 1`, `N ≡ 1, 2 (mod 4)`, `D = −4N` fundamental, a base vector `c₀ ∈ E(N)` and
`W = [−c₀ : c₀]` (the class carrying `φ_{c₀}` to `φ_{−c₀} = −φ_{c₀}`):

`pairCount_eq_genus : Y(k₊, k₋) = 288 · Σ_{S ⊆ P(D)} χ_S(W⁻¹)·r_S(k₊)·r_S(k₋)`,

the sum over all sets `S` of prime discriminants of `D`, `r_S = r_{D_S, D/D_S}`. The steps:
`Y = Σ_{c, a} 4ν([a : c], k₊)ν([−a : c], k₋)` (`intertwinerPairCount_eq`); `[−a : c] =
[−c : c]·[a : c]⁻¹` and `[−c : c] = W·[c : c₀]⁻²` (`classOf_trans`, `classOf_neg`); both sums
over vectors are `12`-to-one onto `Cl(K)` (`sum_classOf`); the squaring map is `|Cl[2]|`-to-one
onto `Cl²` (`sum_mul_self`); the genus expansion `sum_classPairs_isSquare` and
`2·|Cl[2]| = 2^t` (`two_mul_card_twoTorsion_eq_two_pow`).
-/

open Quaternion NumberField Submodule QuadraticAlgebra
open scoped nonZeroDivisors

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.S73.QuaternionOrders TauTrack.S73.OptimalEmbeddingsPic

open Classical in
/-- **The squaring map is `|G[2]|`-to-one onto the squares.** -/
theorem sum_mul_self {G : Type*} [CommGroup G] [Fintype G] (F : G → ℂ) :
    ∑ B, F (B * B) =
      ((Finset.univ.filter fun g : G ↦ g * g = 1).card : ℂ) *
        ∑ Z, (if IsSquare Z then F Z else 0) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun B ↦ B * B) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  rw [Finset.sum_congr rfl fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2], Finset.sum_const,
    nsmul_eq_mul]
  split_ifs with hZ
  · obtain ⟨C, rfl⟩ := hZ
    congr 2
    refine Finset.card_bij' (fun B _ ↦ C⁻¹ * B) (fun g _ ↦ C * g) ?_ ?_ ?_ ?_
    · intro B hB
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
      rw [mul_mul_mul_comm, hB]
      group
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [mul_mul_mul_comm, hg, mul_one]
    · intro B _
      group
    · intro g _
      group
  · have : Finset.univ.filter (fun B : G ↦ B * B = Z) = ∅ := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      exact hZ ⟨B, h.symm⟩
    rw [this, Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero]

open Classical in
/-- **Reindexing by `Y = Z·X⁻¹`.** -/
theorem sum_isSquare_reindex {G : Type*} [CommGroup G] [Fintype G] (W : G) (f g : G → ℂ) :
    ∑ Z, (if IsSquare (W * Z⁻¹) then ∑ X, f X * g (Z * X⁻¹) else 0) =
      ∑ X, ∑ Y, (if IsSquare (X * Y * W⁻¹) then f X * g Y else 0) := by
  classical
  have hsq : ∀ A : G, IsSquare A⁻¹ ↔ IsSquare A := fun A ↦ isSquare_inv
  calc ∑ Z, (if IsSquare (W * Z⁻¹) then ∑ X, f X * g (Z * X⁻¹) else 0)
      = ∑ Z, ∑ X, (if IsSquare (W * Z⁻¹) then f X * g (Z * X⁻¹) else 0) := by
        refine Finset.sum_congr rfl fun Z _ ↦ ?_
        split_ifs <;> simp
    _ = ∑ X, ∑ Z, (if IsSquare (W * Z⁻¹) then f X * g (Z * X⁻¹) else 0) := Finset.sum_comm
    _ = ∑ X, ∑ Y, (if IsSquare (X * Y * W⁻¹) then f X * g Y else 0) := by
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        refine Fintype.sum_equiv (Equiv.mulRight X⁻¹) _ _ fun Z ↦ ?_
        simp only [Equiv.coe_mulRight]
        have e : X * (Z * X⁻¹) * W⁻¹ = (W * Z⁻¹)⁻¹ := by
          rw [mul_inv_rev, inv_inv, mul_comm Z X⁻¹, mul_inv_cancel_left]
        simp only [e, hsq]

section Field

variable {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)]

local notation "𝕂" => QuadraticAlgebra ℚ (D : ℚ) 0

variable {N : ℕ}

open GrossGenus in
/-- **The pair count as a genus sum**: `Y(k₊, k₋) = 288·Σ_S χ_S(W⁻¹)·r_S(k₊)·r_S(k₋)` with
`W = [−c₀ : c₀]`. -/
theorem pairCount_eq_genus (hN1 : 1 < N) (hN4 : N % 4 = 1 ∨ N % 4 = 2)
    (hD : D = -(4 * N : ℤ)) (hfund : Int.IsFundamentalDiscr D) {c₀ : ℤ × ℤ × ℤ}
    (hc₀ : c₀ ∈ vec3 N) {kp km : ℕ} (hkp : 0 < kp) (hkm : 0 < km) :
    (intertwinerPairCount N kp km : ℂ) = 288 *
      ∑ S ∈ (primeDiscrsOf hfund).powerset,
        if hS : S ⊆ primeDiscrsOf hfund then
          let D₁ := ∏ P ∈ S, P
          let D₂ := ∏ Q ∈ primeDiscrsOf hfund \ S, Q
          letI : NeZero D₁.natAbs :=
            neZero_natAbs_of_isFundamentalDiscr (isFundamentalDiscr_prod_subset hfund hS)
          letI : NeZero D₂.natAbs := neZero_natAbs_of_isFundamentalDiscr
            (isFundamentalDiscr_prod_subset hfund Finset.sdiff_subset)
          (genusCharClassGroup (by omega) hfund hS (classOf hN4 hD hfund (-c₀) c₀)⁻¹ : ℂ) *
            rGenus D₁ D₂ (isFundamentalDiscr_prod_subset hfund hS)
              (isFundamentalDiscr_prod_subset hfund Finset.sdiff_subset) kp *
            rGenus D₁ D₂ (isFundamentalDiscr_prod_subset hfund hS)
              (isFundamentalDiscr_prod_subset hfund Finset.sdiff_subset) km
        else 0 := by
  classical
  have hD0 : D < 0 := by omega
  have : NeZero D.natAbs := neZero_natAbs_of_isFundamentalDiscr hfund
  set cl := classOf hN4 hD hfund with hcl
  set W₀ := cl (-c₀) c₀ with hW₀
  let ν : ClassGroup (𝓞 𝕂) → ℕ → ℂ := fun X k ↦ (idealClassCount X k : ℂ)
  let G : ClassGroup (𝓞 𝕂) → ℂ := fun Z ↦ ∑ X, 4 * ν X kp * ν (Z * X⁻¹) km
  have h1 : (intertwinerPairCount N kp km : ℂ) =
      ∑ c ∈ vec3 N, ∑ a ∈ vec3 N, 4 * ν (cl a c) kp * ν (cl (-a) c) km := by
    rw [intertwinerPairCount_eq hN1 hN4 hD hfund hkp hkm, Finset.sum_comm]
    push_cast
    rfl
  have h2 : ∀ a ∈ vec3 N, ∀ c ∈ vec3 N, cl (-a) c = cl (-c) c * (cl a c)⁻¹ := by
    intro a ha c hc
    rw [hcl, classOf_trans hN4 hD hfund (neg_mem_vec3 ha) hc (neg_mem_vec3 hc),
      classOf_neg hN4 hD hfund ha hc]
  have h3 : ∀ c ∈ vec3 N, cl (-c) c = W₀ * (cl c c₀ * cl c c₀)⁻¹ := by
    intro c hc
    have e1 := classOf_trans hN4 hD hfund (neg_mem_vec3 hc) hc hc₀
    have e2 := classOf_trans hN4 hD hfund (neg_mem_vec3 hc) hc₀ (neg_mem_vec3 hc₀)
    have e3 := classOf_neg hN4 hD hfund hc hc₀
    have e4 := classOf_trans hN4 hD hfund hc hc hc₀
    rw [classOf_self hN4 hD hfund hc] at e4
    have e5 : cl c₀ c = (cl c c₀)⁻¹ := eq_inv_of_mul_eq_one_left e4.symm
    rw [hcl, e1, e2, e3, ← hcl, e5, hW₀]
    simp only [mul_inv]
    ac_rfl
  have h4 : ∀ c ∈ vec3 N, ∑ a ∈ vec3 N, 4 * ν (cl a c) kp * ν (cl (-a) c) km =
      12 • G (cl (-c) c) := by
    intro c hc
    rw [← sum_classOf hN1 hN4 hD hfund hc (fun X ↦ 4 * ν X kp * ν (cl (-c) c * X⁻¹) km)]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [h2 a ha c hc]
  have h5 : ∑ c ∈ vec3 N, 12 • G (cl (-c) c) = 12 • (12 • ∑ B, G (W₀ * (B * B)⁻¹)) := by
    rw [← Finset.smul_sum, ← sum_classOf hN1 hN4 hD hfund hc₀ (fun B ↦ G (W₀ * (B * B)⁻¹))]
    exact congrArg (12 • ·) (Finset.sum_congr rfl fun c hc ↦ by rw [h3 c hc])
  have h6 : ∑ B, G (W₀ * (B * B)⁻¹) =
      ((Finset.univ.filter fun g : ClassGroup (𝓞 𝕂) ↦ g * g = 1).card : ℂ) *
        ∑ X, ∑ Y, (if IsSquare (X * Y * W₀⁻¹) then 4 * ν X kp * ν Y km else 0) := by
    rw [sum_mul_self (fun Z ↦ G (W₀ * Z⁻¹))]
    congr 1
    rw [← sum_isSquare_reindex W₀ (fun X ↦ 4 * ν X kp) (fun Y ↦ ν Y km)]
    refine Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulLeft W₀)) _ _ fun Z ↦ ?_
    simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft, inv_inv, mul_inv_rev,
      mul_inv_cancel_right, G]
    have e : W₀ * (Z * W₀⁻¹) = Z := by rw [mul_comm Z, mul_inv_cancel_left]
    simp only [e]
  have hpairs := sum_classPairs_isSquare hD0 hfund kp km W₀⁻¹
  have htors := TauTrack.GrossZagier.GrossGenusTheory.two_mul_card_twoTorsion_eq_two_pow hD0 hfund
  have h7 : ∑ X, ∑ Y, (if IsSquare (X * Y * W₀⁻¹) then 4 * ν X kp * ν Y km else 0) =
      4 * ∑ X, ∑ Y, (if IsSquare (X * Y * W₀⁻¹) then ν X kp * ν Y km else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    split_ifs <;> ring
  rw [h1, Finset.sum_congr rfl h4, h5, h6, h7]
  have htc : (2 : ℂ) * ((Finset.univ.filter fun g : ClassGroup (𝓞 𝕂) ↦ g * g = 1).card : ℂ) =
      (2 : ℂ) ^ (primeDiscrsOf hfund).card := by exact_mod_cast htors
  simp only [ν]
  rw [← hpairs, ← htc]
  simp only [smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

end Field

end TauTrack.GrossZagier.TunnellClasses
