
import TauTrack.GrossZagier.TunnellClassesHurwitzHom
import TauTrack.GrossZagier.TunnellClassesHurwitzFine

set_option maxHeartbeats 1600000


/-!
For pure `α = φ_a`, `β = φ_c` of norm `N` the fine count `fineCount N k₊ k₋` counts the `b ∈ 𝒪`
with `nrd(αb + bβ) = k₊`, `nrd(αb − bβ) = k₋`. Writing `y₊ = αb + bβ` (`αy₊ = y₊β`) and
`y₋ = αb − bβ` (`αy₋ = −y₋β`), the *pair count*

`Y(k₊, k₋) = Σ_{a, c} #{y₊ : αy₊ = y₊β, nrd y₊ = k₊} · #{y₋ : αy₋ = −y₋β, nrd y₋ = k₋}`

counts the pairs `(y₊, y₋)` without the gluing condition `b = −α(y₊ + y₋)/(2N) ∈ 𝒪`
(`docs/TUNNELL-CLASSES-1-2.md` §11.4). Since `−φ_a = φ_{−a}`, both factors are intertwiner counts,
and `ncard_homSet` turns `Y` into a sum of products of ideal-class counts (`intertwinerPairCount_eq`).

`sum_classPairs_isSquare` is the genus expansion of a sum over pairs of classes whose product is
a square up to a fixed class `W`:
`2^t · Σ_{X, Y : XYW ∈ Cl²} ν(X, k₁)·ν(Y, k₂) = Σ_S χ_S(W)·r_S(k₁)·r_S(k₂)`.
-/

open Quaternion NumberField Submodule QuadraticAlgebra
open scoped nonZeroDivisors

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.S73.QuaternionOrders TauTrack.S73.OptimalEmbeddingsPic TauTrack.S73.HurwitzOrbits
open TauTrack.S73.HurwitzOrbitsQuadratic TauCeti.QuadraticOrder
open TauTrack.S73.HurwitzEmbeddings TauTrack.S73.HurwitzClassOne

theorem neg_mem_vec3 {N : ℕ} {a : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N) : -a ∈ vec3 N := by
  rw [mem_vec3] at ha ⊢
  simpa only [Prod.fst_neg, Prod.snd_neg, neg_sq] using ha

theorem pureQ_neg (a : ℤ × ℤ × ℤ) :
    pureQ (-a).1 (-a).2.1 (-a).2.2 = -pureQ a.1 a.2.1 a.2.2 := by
  ext <;> simp [pureQ]

/-- **The pair count** `Y(k₊, k₋)`. -/
noncomputable def intertwinerPairCount (N kp km : ℕ) : ℕ :=
  ∑ a ∈ vec3 N, ∑ c ∈ vec3 N,
    (homSet (pureQ a.1 a.2.1 a.2.2) (pureQ c.1 c.2.1 c.2.2) kp).ncard *
      (homSet (pureQ (-a).1 (-a).2.1 (-a).2.2) (pureQ c.1 c.2.1 c.2.2) km).ncard

section Field

variable {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)]

local notation "𝕂" => QuadraticAlgebra ℚ (D : ℚ) 0

variable {N : ℕ}

/-- The class `[𝔦]` with `[𝔦]φ_c = φ_a` (`1` off `vec3 N`). -/
noncomputable def classOf (hN4 : N % 4 = 1 ∨ N % 4 = 2) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) (a c : ℤ × ℤ × ℤ) : ClassGroup (𝓞 𝕂) :=
  if h : a ∈ vec3 N ∧ c ∈ vec3 N then
    ClassGroup.mk0 (exists_actsI hN4 hD hfund h.1 h.2).choose
  else 1

theorem ncard_homSet_eq_classOf (hN1 : 1 < N) (hN4 : N % 4 = 1 ∨ N % 4 = 2)
    (hD : D = -(4 * N : ℤ)) (hfund : Int.IsFundamentalDiscr D) {a c : ℤ × ℤ × ℤ}
    (ha : a ∈ vec3 N) (hc : c ∈ vec3 N) {k : ℕ} (hk : 0 < k) :
    (homSet (pureQ a.1 a.2.1 a.2.2) (pureQ c.1 c.2.1 c.2.2) k).ncard =
      2 * GrossGenus.idealClassCount (classOf hN4 hD hfund a c) k := by
  rw [classOf, dite_cond_eq_true (eq_true ⟨ha, hc⟩)]
  exact ncard_homSet hD hN1 hfund ha hc (exists_actsI hN4 hD hfund ha hc).choose_spec hk

/-- **`Y(k₊, k₋) = Σ_{a, c} 4·ν([a : c], k₊)·ν([−a : c], k₋)`.** -/
theorem intertwinerPairCount_eq (hN1 : 1 < N) (hN4 : N % 4 = 1 ∨ N % 4 = 2)
    (hD : D = -(4 * N : ℤ)) (hfund : Int.IsFundamentalDiscr D) {kp km : ℕ} (hkp : 0 < kp)
    (hkm : 0 < km) :
    intertwinerPairCount N kp km = ∑ a ∈ vec3 N, ∑ c ∈ vec3 N,
      4 * GrossGenus.idealClassCount (classOf hN4 hD hfund a c) kp *
        GrossGenus.idealClassCount (classOf hN4 hD hfund (-a) c) km := by
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun c hc ↦ ?_
  rw [ncard_homSet_eq_classOf hN1 hN4 hD hfund ha hc hkp,
    ncard_homSet_eq_classOf hN1 hN4 hD hfund (neg_mem_vec3 ha) hc hkm]
  ring

end Field

/-! ## Genus expansion of a square-twisted sum over pairs of classes -/

section Genus

open GrossGenus

open Classical in
/-- **`2^t·Σ_{XYW ∈ Cl²} ν(X, k₁)ν(Y, k₂) = Σ_S χ_S(W)·r_S(k₁)·r_S(k₂)`.** -/
theorem sum_classPairs_isSquare {D : ℤ} (hD_neg : D < 0) (hfund : Int.IsFundamentalDiscr D)
    (k₁ k₂ : ℕ) :
    let : Fact (¬ IsSquare (D : ℚ)) := ⟨QuadFieldConj.not_isSquare_rat_of_neg hD_neg⟩
    ∀ W : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
    (2 : ℂ) ^ (primeDiscrsOf hfund).card *
        ∑ X : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
          ∑ Y : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
            (if IsSquare (X * Y * W) then
              (idealClassCount X k₁ : ℂ) * (idealClassCount Y k₂ : ℂ) else 0) =
      ∑ S ∈ (primeDiscrsOf hfund).powerset,
        if hS : S ⊆ primeDiscrsOf hfund then
          let D₁ := ∏ P ∈ S, P
          let D₂ := ∏ Q ∈ primeDiscrsOf hfund \ S, Q
          letI : NeZero D₁.natAbs :=
            neZero_natAbs_of_isFundamentalDiscr (isFundamentalDiscr_prod_subset hfund hS)
          letI : NeZero D₂.natAbs := neZero_natAbs_of_isFundamentalDiscr
            (isFundamentalDiscr_prod_subset hfund Finset.sdiff_subset)
          (genusCharClassGroup hD_neg hfund hS W : ℂ) *
            rGenus D₁ D₂ (isFundamentalDiscr_prod_subset hfund hS)
              (isFundamentalDiscr_prod_subset hfund Finset.sdiff_subset) k₁ *
            rGenus D₁ D₂ (isFundamentalDiscr_prod_subset hfund hS)
              (isFundamentalDiscr_prod_subset hfund Finset.sdiff_subset) k₂
        else 0 := by
  intro _ W
  classical
  set P := primeDiscrsOf hfund
  have key : ∀ X Y : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      (2 : ℂ) ^ P.card * (if IsSquare (X * Y * W) then
        (idealClassCount X k₁ : ℂ) * (idealClassCount Y k₂ : ℂ) else 0) =
      ∑ S ∈ P.powerset, if hS : S ⊆ P then
        (genusCharClassGroup hD_neg hfund hS W : ℂ) *
          ((genusCharClassGroup hD_neg hfund hS X : ℂ) * (idealClassCount X k₁ : ℂ)) *
          ((genusCharClassGroup hD_neg hfund hS Y : ℂ) * (idealClassCount Y k₂ : ℂ))
        else 0 := by
    intro X Y
    have h := sum_genusCharClassGroup_powerset_eq hD_neg hfund (X * Y * W)
    rw [show (2 : ℂ) ^ P.card * (if IsSquare (X * Y * W) then
        (idealClassCount X k₁ : ℂ) * (idealClassCount Y k₂ : ℂ) else 0) =
        (if IsSquare (X * Y * W) then (2 : ℂ) ^ P.card else 0) *
          ((idealClassCount X k₁ : ℂ) * (idealClassCount Y k₂ : ℂ)) by
      split_ifs <;> simp, ← h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs with hS
    · rw [map_mul, map_mul]
      push_cast
      ring
    · simp
  calc (2 : ℂ) ^ P.card * ∑ X, ∑ Y, (if IsSquare (X * Y * W) then
          (idealClassCount X k₁ : ℂ) * (idealClassCount Y k₂ : ℂ) else 0)
      = ∑ X, ∑ Y, ∑ S ∈ P.powerset, (if hS : S ⊆ P then
          (genusCharClassGroup hD_neg hfund hS W : ℂ) *
          ((genusCharClassGroup hD_neg hfund hS X : ℂ) * (idealClassCount X k₁ : ℂ)) *
          ((genusCharClassGroup hD_neg hfund hS Y : ℂ) * (idealClassCount Y k₂ : ℂ))
          else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun Y _ ↦ key X Y
    _ = ∑ S ∈ P.powerset, ∑ X, ∑ Y, (if hS : S ⊆ P then
          (genusCharClassGroup hD_neg hfund hS W : ℂ) *
          ((genusCharClassGroup hD_neg hfund hS X : ℂ) * (idealClassCount X k₁ : ℂ)) *
          ((genusCharClassGroup hD_neg hfund hS Y : ℂ) * (idealClassCount Y k₂ : ℂ))
          else 0) := by
        refine (Finset.sum_congr rfl fun X _ ↦ Finset.sum_comm).trans ?_
        exact Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun S hS' ↦ ?_
        have hS := Finset.mem_powerset.mp hS'
        rw [dif_pos hS]
        simp only
        have h1 := sum_genusChar_idealClassCount_eq_rGenus hD_neg hfund hS k₁
        have h2 := sum_genusChar_idealClassCount_eq_rGenus hD_neg hfund hS k₂
        simp only at h1 h2
        rw [← h1, ← h2, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Y _ ↦ ?_
        rw [dif_pos hS]
        ring

end Genus

end TauTrack.GrossZagier.TunnellClasses
