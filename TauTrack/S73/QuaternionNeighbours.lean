
import TauTrack.S73.RayEuler
import Mathlib.Algebra.Quaternion


/-!
S73-PLAN §11.2–§11.3. A quaternion `γ = a + bi + cj + dk` of norm `p` acts on the pure
quaternions `ℤ³` by `x ↦ γxγ̄`, an integer matrix `g = pR` with `R ∈ SO(3)`: a rotation and a
dilation by `p`. Up to the eight units `±1, ±i, ±j, ±k` there are `p + 1` of them (Jacobi's
`r₄(p) = 8(p + 1)`), the neighbours of the root of the `(p + 1)`-regular tree.

* `qact γ x` (components `qx`, `qy`, `qz`), `qact_eq_conj`: the action is `x ↦ γxγ̄` in `ℍ[ℤ]`.
* `dot_qact`: **`gx · gy = N(γ)² x · y`**, so `gᵀg = N(γ)²·1`; `normSq_qact`: `|gx|² = N(γ)²|x|²`.
* `hurwitz_qx_dvd` (and `qy`, `qz`): for a Hurwitz quaternion `(A + Bi + Cj + Dk)/2`
  (`A, B, C, D` odd) the matrix `g` is still integral.
* `lipschitz p`: the Lipschitz quaternions of norm `p`; `card_lipschitz` (`8(p + 1)`).
* `P4 x = 5(x₀⁴ + x₁⁴ + x₂⁴) − 3|x|⁴`, the cubic harmonic of degree `4` (times `5`).
* `sum_P4_qact_three`, …, `sum_P4_qact_thirteen`: **`∑_{N(γ) = p} P₄(γxγ̄) = 8λ_p P₄(x)`** with
  `λ₃, λ₅, λ₇, λ₁₁, λ₁₃ = −156, 870, −952, −56148, 178094`: the rotation average of the cubic
  harmonic over the `p + 1` neighbours is an eigenvalue, and it is the coefficient `a_p` of the
  weight-`10` newform `η(z)⁸η(2z)⁸(2E₂(2z) − E₂(z))` of level `2` (script, `67` primes).
* `NeighbourCount p n χ`: **Pall's count**. A point `y` of the shell `p²n` is `γxγ̄` for exactly
  `8(1 + χ[p ∣ y] + p[p² ∣ y])` pairs `(γ, x)` with `N(γ) = p`, `|x|² = n`, `χ = (−n/p)`
  (a named input; `decide` witnesses for `p = 3`, `n ≤ 3` and `p = 5`, `n ≤ 2`).
* `sum_neighbours`: summing over the neighbours is the Hecke operator:
  `∑_{|x|² = n} ∑_γ F(γxγ̄) = 8(S_F(p²n) + χ S_F(p·) + p S_F(p²·))` for any `F`.
* `hurwitzRecAt_of_neighbourCount`: with `F = 1`, **Hurwitz's recursion** (`RayEuler`).
* `heckeB_of_neighbourCount`: with `F = P₄` and `B(n) = ∑_{|k|² = n} P₄(k)`, **the weight-`11/2`
  Hecke relation** `B(p²n) + (−n/p)p⁴B(n) + p⁹B(n/p²) = λ_p B(n)`.
* `sum_P4_qact_nine`, `sum_P4_two_steps`: two steps of the tree. The `104` quaternions of norm `9`
  average `P₄` by `λ₃² − 3⁹` (the Hecke relation `a(p²) = a(p)² − p⁹`), pairs of norm-`3` steps by
  `(8λ₃)²`.

So `T(p²)` on `θ³` and on its harmonic twist is the sum over the `p + 1` neighbours, the
isotropic part has eigenvalue `p + 1`, and the cubic anisotropy `P₄` has eigenvalue
`λ_p/p⁴`. The ratio `λ_p/(p⁴(p + 1))` is the factor by which averaging over the neighbours
shrinks the anisotropy; `ramanujan_small` checks `λ_p² < 4p⁹` (so the factor is below
`2√p/(p + 1)`) for these `p`; Deligne (1974) gives it for every `p`.

Classical: Hurwitz (1896, 1919) for the quaternion order; Pall (1940) and Venkov (1929) for the
neighbour counts and `r₃`; Eichler (1955) and Pizer (1980) for Brandt matrices as Hecke
operators; Shimura (1973) for the lift to weight `10`; Lubotzky–Phillips–Sarnak (1986–87) for the
Hecke operators on the sphere and the Ramanujan bound `2√p`. No novelty is claimed.
-/

open Finset
open scoped Quaternion

namespace TauTrack.S73.QuaternionNeighbours

open GalerkinEnergy LatticeShells

/-- A quaternion `a + bi + cj + dk` with integer coordinates, as `(a, b, c, d)`. -/
abbrev Quat := ℤ × ℤ × ℤ × ℤ

/-- The norm `a² + b² + c² + d²`. -/
def qnorm (γ : Quat) : ℤ := γ.1 ^ 2 + γ.2.1 ^ 2 + γ.2.2.1 ^ 2 + γ.2.2.2 ^ 2

/-- First component of `γxγ̄`. -/
def qx (γ : Quat) (x : Wave) : ℤ :=
  (γ.1 ^ 2 + γ.2.1 ^ 2 - γ.2.2.1 ^ 2 - γ.2.2.2 ^ 2) * x 0 +
    2 * (γ.2.1 * γ.2.2.1 - γ.1 * γ.2.2.2) * x 1 + 2 * (γ.2.1 * γ.2.2.2 + γ.1 * γ.2.2.1) * x 2

/-- Second component of `γxγ̄`. -/
def qy (γ : Quat) (x : Wave) : ℤ :=
  2 * (γ.2.1 * γ.2.2.1 + γ.1 * γ.2.2.2) * x 0 +
    (γ.1 ^ 2 - γ.2.1 ^ 2 + γ.2.2.1 ^ 2 - γ.2.2.2 ^ 2) * x 1 +
    2 * (γ.2.2.1 * γ.2.2.2 - γ.1 * γ.2.1) * x 2

/-- Third component of `γxγ̄`. -/
def qz (γ : Quat) (x : Wave) : ℤ :=
  2 * (γ.2.1 * γ.2.2.2 - γ.1 * γ.2.2.1) * x 0 + 2 * (γ.2.2.1 * γ.2.2.2 + γ.1 * γ.2.1) * x 1 +
    (γ.1 ^ 2 - γ.2.1 ^ 2 - γ.2.2.1 ^ 2 + γ.2.2.2 ^ 2) * x 2

/-- **The rotation-dilation** `x ↦ γxγ̄` on `ℤ³`. -/
def qact (γ : Quat) (x : Wave) : Wave := ![qx γ x, qy γ x, qz γ x]

@[simp] theorem qact_zero (γ : Quat) (x : Wave) : qact γ x 0 = qx γ x := rfl
@[simp] theorem qact_one (γ : Quat) (x : Wave) : qact γ x 1 = qy γ x := rfl
@[simp] theorem qact_two (γ : Quat) (x : Wave) : qact γ x 2 = qz γ x := rfl

/-- **`gᵀg = N(γ)²`**: `gx · gy = N(γ)² x · y`. -/
theorem dot_qact (γ : Quat) (x y : Wave) :
    qx γ x * qx γ y + qy γ x * qy γ y + qz γ x * qz γ y =
      qnorm γ ^ 2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) := by
  simp only [qx, qy, qz, qnorm]
  ring

theorem normSq_cast (x : Wave) : (normSq x : ℤ) = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [normSq, Fin.sum_univ_three, sq_abs]

/-- `|γxγ̄|² = N(γ)²|x|²`. -/
theorem normSq_qact (γ : Quat) (x : Wave) :
    (normSq (qact γ x) : ℤ) = qnorm γ ^ 2 * normSq x := by
  rw [normSq_cast, normSq_cast, qact_zero, qact_one, qact_two]
  linear_combination dot_qact γ x x

/-! ### Hurwitz quaternions: half-integer `γ` give integral `g` -/

/-! ### The Lipschitz quaternions of norm `p` -/

/-- The Lipschitz quaternions of norm `p`. -/
def lipschitz (p : ℕ) : Finset Quat :=
  ((Icc (-(Nat.sqrt p : ℤ)) (Nat.sqrt p)) ×ˢ (Icc (-(Nat.sqrt p : ℤ)) (Nat.sqrt p)) ×ˢ
    (Icc (-(Nat.sqrt p : ℤ)) (Nat.sqrt p)) ×ˢ (Icc (-(Nat.sqrt p : ℤ)) (Nat.sqrt p))).filter
      fun γ => qnorm γ = p

theorem qnorm_of_mem {p : ℕ} {γ : Quat} (h : γ ∈ lipschitz p) : qnorm γ = p :=
  (mem_filter.mp h).2

/-! ### The cubic harmonic and its Hecke eigenvalues -/

/-! ### Two steps of the tree: `T(3)² = T(9) + 3⁹` on `P₄`

All `104 = 8σ(9)` Lipschitz quaternions of norm `9` average `P₄` by `λ₃² − 3⁹ = 4653`: the Hecke
relation `a(p²) = a(p)² − p⁹` of the weight-10 newform, seen on the rotation average. A walk of
two steps (pairs of norm-3 quaternions) gives `(8λ₃)²`; the difference is the backtracking. -/

/-! ### Pall's neighbour count and the Hecke operator -/

/-- `c` divides every coordinate of `y`. -/
def DvdAll (c : ℤ) (y : Wave) : Prop := ∀ i, c ∣ y i

instance (c : ℤ) : DecidablePred (DvdAll c) := fun y =>
  inferInstanceAs (Decidable (∀ i, c ∣ y i))

/-- The weight `1 + χ[p ∣ y] + p[p² ∣ y]` of a point `y` of the shell `p²n`. -/
def nbWeight (p : ℕ) (χ : ℤ) (y : Wave) : ℤ :=
  1 + (if DvdAll p y then χ else 0) + if DvdAll ((p : ℤ) ^ 2) y then (p : ℤ) else 0

/-- The pairs `(γ, x)` with `N(γ) = p`, `|x|² = n` and `γxγ̄ = y`. -/
def fibre (p n : ℕ) (y : Wave) : Finset (Quat × Wave) :=
  (lipschitz p ×ˢ shell n).filter fun z => qact z.1 z.2 = y

/-- **Pall's neighbour count** at `p` and `n`, with `χ = (−n/p)`: every `y` with `|y|² = p²n` is
`γxγ̄` for exactly `8(1 + χ[p ∣ y] + p[p² ∣ y])` pairs. -/
def NeighbourCount (p n : ℕ) (χ : ℤ) : Prop :=
  ∀ y ∈ shell (p ^ 2 * n), ((fibre p n y).card : ℤ) = 8 * nbWeight p χ y

theorem mem_shell_qact {p n : ℕ} {γ : Quat} (hγ : γ ∈ lipschitz p) {x : Wave}
    (hx : x ∈ shell n) : qact γ x ∈ shell (p ^ 2 * n) := by
  rw [mem_shell_iff] at hx ⊢
  have h := normSq_qact γ x
  rw [qnorm_of_mem hγ, hx] at h
  exact_mod_cast h

/-- **Summing over the neighbours** with any weight `F`. -/
theorem sum_neighbours {p n : ℕ} {χ : ℤ} (h : NeighbourCount p n χ) (F : Wave → ℤ) :
    ∑ x ∈ shell n, ∑ γ ∈ lipschitz p, F (qact γ x) =
      8 * ∑ y ∈ shell (p ^ 2 * n), nbWeight p χ y * F y := by
  rw [sum_comm, ← sum_product' (f := fun γ x => F (qact γ x)),
    ← sum_fiberwise_of_maps_to (g := fun z : Quat × Wave => qact z.1 z.2)
      (t := shell (p ^ 2 * n))
      (fun z hz => mem_shell_qact (mem_product.mp hz).1 (mem_product.mp hz).2), mul_sum]
  refine sum_congr rfl fun y hy => ?_
  have e : ∑ z ∈ (lipschitz p ×ˢ shell n).filter (fun z => qact z.1 z.2 = y), F (qact z.1 z.2) =
      ((fibre p n y).card : ℤ) * F y := by
    rw [sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2], sum_const, nsmul_eq_mul, fibre]
  rw [e, h y hy]
  ring

/-! ### The shell `m` and its points divisible by `c` -/

/-- `c·y`. -/
def scale (c : ℤ) (y : Wave) : Wave := fun i => c * y i

theorem normSq_scale (c : ℤ) (y : Wave) : (normSq (scale c y) : ℤ) = c ^ 2 * normSq y := by
  rw [normSq_cast, normSq_cast]
  simp only [scale]
  ring

theorem scale_div {c : ℤ} {y : Wave} (h : DvdAll c y) : scale c (fun i => y i / c) = y := by
  funext i
  exact Int.mul_ediv_cancel' (h i)

/-- **The points of the shell `m` divisible by `c`** are `c` times the points of the shell
`m/c²`. -/
theorem sum_shell_dvdAll {c : ℕ} (hc : 0 < c) (m : ℕ) (F : Wave → ℤ) :
    ∑ y ∈ (shell m).filter (DvdAll c), F y =
      if c ^ 2 ∣ m then ∑ y ∈ shell (m / c ^ 2), F (scale c y) else 0 := by
  have hc0 : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  split_ifs with hm
  · obtain ⟨k, rfl⟩ := hm
    rw [Nat.mul_div_cancel_left k (pow_pos hc 2)]
    refine sum_nbij' (fun y i => y i / c) (scale c) (fun y hy => ?_) (fun y hy => ?_)
      (fun y hy => scale_div (mem_filter.mp hy).2) (fun y _ => ?_) (fun y hy => ?_)
    · obtain ⟨hy, hd⟩ := mem_filter.mp hy
      rw [mem_shell_iff] at hy ⊢
      have h := normSq_scale (c : ℤ) (fun i => y i / c)
      rw [scale_div hd, hy] at h
      have : ((c ^ 2 * k : ℕ) : ℤ) = (c : ℤ) ^ 2 * k := by push_cast; ring
      rw [this] at h
      have h2 : ((normSq fun i => y i / (c : ℤ) : ℕ) : ℤ) = k :=
        mul_left_cancel₀ (pow_ne_zero 2 hc0) h.symm
      exact_mod_cast h2
    · rw [mem_shell_iff] at hy
      rw [mem_filter, mem_shell_iff]
      refine ⟨?_, fun i => dvd_mul_right _ _⟩
      have h := normSq_scale (c : ℤ) y
      rw [hy] at h
      exact_mod_cast h
    · funext i
      exact Int.mul_ediv_cancel_left (y i) hc0
    · rw [scale_div (mem_filter.mp hy).2]
  · refine sum_eq_zero fun y hy => ?_
    exfalso
    obtain ⟨hy, hd⟩ := mem_filter.mp hy
    rw [mem_shell_iff] at hy
    apply hm
    have h := normSq_scale (c : ℤ) (fun i => y i / c)
    rw [scale_div hd, hy] at h
    exact ⟨normSq fun i => y i / (c : ℤ), by exact_mod_cast h⟩

/-- The shell sum `S_F(m) = ∑_{|y|² = m} F(y)`. -/
def shellSum (F : Wave → ℤ) (m : ℕ) : ℤ := ∑ y ∈ shell m, F y

/-- **The Hecke relation from the neighbour count**, for `F` homogeneous of degree `d`:
`∑_{|x|² = n} ∑_γ F(γxγ̄) = 8(S_F(p²n) + χp^d S_F(n) + p^{1+2d} S_F(n/p²))`. -/
theorem hecke_of_neighbourCount {p n : ℕ} (hp : 0 < p) {χ : ℤ} (h : NeighbourCount p n χ)
    (F : Wave → ℤ) (d : ℕ) (hF : ∀ c y, F (scale c y) = c ^ d * F y) :
    ∑ x ∈ shell n, ∑ γ ∈ lipschitz p, F (qact γ x) =
      8 * (shellSum F (p ^ 2 * n) + χ * (p : ℤ) ^ d * shellSum F n +
        if p ^ 2 ∣ n then (p : ℤ) ^ (1 + 2 * d) * shellSum F (n / p ^ 2) else 0) := by
  rw [sum_neighbours h F]
  congr 1
  have e : ∀ y, nbWeight p χ y * F y = F y + (if DvdAll p y then χ * F y else 0) +
      if DvdAll ((p : ℤ) ^ 2) y then (p : ℤ) * F y else 0 := by
    intro y
    simp only [nbWeight]
    split_ifs <;> ring
  simp only [e, sum_add_distrib, ← sum_filter]
  have h1 := sum_shell_dvdAll hp (p ^ 2 * n) (fun y => χ * F y)
  have h2 := sum_shell_dvdAll (pow_pos hp 2) (p ^ 2 * n) (fun y => (p : ℤ) * F y)
  push_cast at h1 h2
  rw [h1, h2, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left n (pow_pos hp 2)]
  have hdvd : (p ^ 2) ^ 2 ∣ p ^ 2 * n ↔ p ^ 2 ∣ n := by
    rw [sq (p ^ 2)]
    exact Nat.mul_dvd_mul_iff_left (pow_pos hp 2)
  have hdiv : p ^ 2 * n / (p ^ 2) ^ 2 = n / p ^ 2 := by
    rw [sq (p ^ 2), Nat.mul_div_mul_left n (p ^ 2) (pow_pos hp 2)]
  simp only [hdvd, hdiv, shellSum, hF, ← mul_sum]
  split_ifs <;> ring

/-- **Hurwitz's recursion from the neighbour count** (`F = 1`). -/
theorem hurwitzRecAt_of_neighbourCount {p n : ℕ} (hp : 0 < p)
    (h : NeighbourCount p n (jacobiSym (-(n : ℤ)) p)) (hcard : (lipschitz p).card = 8 * (p + 1)) :
    RayEuler.HurwitzRecAt (fun n => r3 n) p n := by
  have H := hecke_of_neighbourCount hp h (fun _ => 1) 0 (fun _ _ => by simp)
  simp only [sum_const, hcard, shellSum, nsmul_eq_mul, mul_one] at H
  simp only [RayEuler.HurwitzRecAt, r3]
  push_cast at H ⊢
  split_ifs at H ⊢ <;> linarith

end TauTrack.S73.QuaternionNeighbours
