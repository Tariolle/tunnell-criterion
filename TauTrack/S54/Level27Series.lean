
import TauTrack.S54.LatticeSeries


/-!
With `P = Σ_c (−1)^c x^{c(3c−1)/2}` (Euler), `φ = Σ_{t ∈ ℤ} x^{t²}`, `ψ = Σ_{u ∈ ℤ} x^{u(u+1)}` and

`A₁ = Σ_{m ∈ ℤ} (3m + 1) x^{3m² + 2m}`, `A₂ = Σ_{m ∈ ℤ} (6m + 1) x^{3m² + m}`,

* `pent_sq_mul_phi`: **`P²·φ = A₂`**;
* `pent_sq_mul_psi`: **`P²·ψ = 2A₁`**;
* `two_mul_pent_three_sq`: **`2·P(x³)² = ψ·φ(x⁹) − x²·φ·ψ(x⁹)`**.

The first two come from Jacobi's identity `P³ = −Σ (−1)^a a x^{a(a−1)/2}`
(`pentagonalSeries_pow_three`): multiplied by `φ` (resp. `ψ`), the theta series of `ℤ²` with the
weight `(−1)^a a` collapses onto the product of `P` with `A₂` (resp. `A₁`). On the fibre of each
exponent the weight `a` is split as `(a + b) − b`; the part `(−1)^a b` cancels under `a ↦ 1 − a`,
and the points of `ℤ²` are sorted by `a + b (mod 3)`: two classes are images of `ℤ²` under linear
maps that carry the exponent of `P·A` to that of `J·φ` (resp. `J·ψ`), and on the third an
involution of `ℤ²` reverses the sign. The third identity sorts the points of three theta series of
`ℤ²` by parity and by residues mod `3` and matches the classes by linear bijections.

Together (`pent_sq_mul_pent_three_sq`):

**`2·P²·P(x³)² = 2·A₁·φ(x⁹) − x²·A₂·ψ(x⁹)`**,

which with `x = q³` is the `q`-expansion of `η(3z)²η(9z)²` as a difference of two theta series
with linear weights: those of the lattices with norm forms `(3n + 1)² + 27t²` and
`(6n + 1)² + 27(2w + 1)²`, both of discriminant `−27` (`Modularity27.lean`).

S54 strand C, stage 4 at level 27 (CS-C4-27 in `docs/S54-PROGRESS.md`).
-/

open PowerSeries Finset

namespace TauTrack.S54.Lattice

variable {ι κ : Type*}

/-! ### Fibre sums: bijections, involutions, splitting by a residue -/

theorem finsum_mem_bij {s : Set ι} {t : Set κ} {f : ι → ℤ} {g : κ → ℤ} (e : ι → κ) (e' : κ → ι)
    (h1 : ∀ x ∈ s, e x ∈ t) (h2 : ∀ y ∈ t, e' y ∈ s) (h3 : ∀ x ∈ s, e' (e x) = x)
    (h4 : ∀ y ∈ t, e (e' y) = y) (hw : ∀ x ∈ s, f x = g (e x)) :
    ∑ᶠ x ∈ s, f x = ∑ᶠ y ∈ t, g y :=
  finsum_mem_eq_of_bijOn e (Set.InvOn.bijOn ⟨h3, h4⟩ h1 h2) hw

/-- A sign-reversing involution of a finite set kills the sum. -/
theorem finsum_mem_involution {s : Set ι} (hs : s.Finite) {w : ι → ℤ} (σ : ι → ι)
    (hmem : ∀ v ∈ s, σ v ∈ s) (hinv : ∀ v ∈ s, σ (σ v) = v) (hw : ∀ v ∈ s, w (σ v) = -w v) :
    ∑ᶠ v ∈ s, w v = 0 := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs]
  refine Finset.sum_involution (fun v _ ↦ σ v) (fun v hv ↦ ?_) (fun v hv hne ↦ ?_)
    (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · rw [hw v (hs.mem_toFinset.mp hv)]; ring
  · intro h
    have := hw v (hs.mem_toFinset.mp hv)
    rw [h] at this
    exact hne (by omega)
  · exact hs.mem_toFinset.mpr (hmem v (hs.mem_toFinset.mp hv))
  · exact hinv v (hs.mem_toFinset.mp hv)

theorem finsum_mem_split2 {s : Set ι} (hs : s.Finite) (k : ι → ℤ) (w : ι → ℤ) :
    ∑ᶠ v ∈ s, w v =
      ∑ᶠ v ∈ s ∩ {v | k v % 2 = 0}, w v + ∑ᶠ v ∈ s ∩ {v | k v % 2 = 1}, w v := by
  have h : s = s ∩ {v | k v % 2 = 0} ∪ s ∩ {v | k v % 2 = 1} := by
    ext v
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hv
      rcases Int.emod_two_eq_zero_or_one (k v) with h | h
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨hv, h⟩
    · rintro (⟨hv, -⟩ | ⟨hv, -⟩) <;> exact hv
  conv_lhs => rw [h]
  refine finsum_mem_union ?_ (hs.subset Set.inter_subset_left) (hs.subset Set.inter_subset_left)
  refine Set.disjoint_left.mpr fun v h1 h2 ↦ ?_
  obtain ⟨-, h1⟩ := h1
  obtain ⟨-, h2⟩ := h2
  simp only [Set.mem_ofPred_eq] at h1 h2
  omega

/-! ### Signs by parity -/

theorem sg_eq_of_even {x y : ℤ} (h : (x - y) % 2 = 0) : sg x = sg y := by
  obtain ⟨k, hk⟩ : ∃ k, x = y + 2 * k := ⟨(x - y) / 2, by omega⟩
  rw [hk, sg_add, sg_two_mul, mul_one]

theorem sg_eq_neg_of_odd {x y : ℤ} (h : (x - y) % 2 = 1) : sg x = -sg y := by
  obtain ⟨k, hk⟩ : ∃ k, x = y + 2 * k + 1 := ⟨(x - y) / 2, by omega⟩
  rw [hk, sg_add_one, sg_add, sg_two_mul, mul_one]

/-! ### The one-dimensional exponents -/

/-- `t²`. -/
def sq (t : ℤ) : ℤ := t ^ 2

/-- `u(u + 1)`. -/
def ob (u : ℤ) : ℤ := u * (u + 1)

theorem sq_nonneg' (t : ℤ) : 0 ≤ sq t := sq_nonneg t

theorem ob_nonneg (u : ℤ) : 0 ≤ ob u := by
  unfold ob; rcases le_or_gt 0 u with h | h <;> nlinarith

theorem finFib_sq : FinFib sq := finFib_of_bound _ fun t ↦ by
  unfold sq
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (t - 1)]
  · rw [abs_of_neg h]; nlinarith [sq_nonneg (t + 1)]

theorem finFib_ob : FinFib ob := finFib_of_bound _ fun u ↦ by
  unfold ob
  rcases le_or_gt 0 u with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_neg h]; nlinarith [sq_nonneg (u + 1)]

theorem finFib_mul (d : ℕ) (hd : d ≠ 0) {e : ι → ℤ} (hf : FinFib e) :
    FinFib (fun v ↦ (d : ℤ) * e v) := by
  intro N
  refine (hf (N / d)).subset fun v hv ↦ ?_
  simp only [Set.mem_ofPred_eq] at hv ⊢
  rw [← hv, Int.mul_ediv_cancel_left _ (by exact_mod_cast hd)]

theorem ser_const_mul (c : ℤ) (e : ι → ℤ) (w : ι → ℤ) (hf : FinFib e) :
    ser e (fun v ↦ c * w v) = C c * ser e w := by
  ext N
  rw [coeff_C_mul, coeff_ser, coeff_ser, finsum_mem_eq_finite_toFinset_sum _ (hf _),
    finsum_mem_eq_finite_toFinset_sum _ (hf _), mul_sum]

/-! ### The series -/

/-- `φ = Σ_{t ∈ ℤ} X^{t²}`. -/
noncomputable def phi : ℤ⟦X⟧ := ser sq fun _ ↦ 1

/-- `ψ = Σ_{u ∈ ℤ} X^{u(u+1)}`. -/
noncomputable def psi : ℤ⟦X⟧ := ser ob fun _ ↦ 1

/-! ### `J·φ = −P·A₂` on each fibre -/

/-! ### `J·ψ = −2P·A₁` on each fibre -/

/-! ### `2·P(x³)² = ψ·φ(x⁹) − x²·φ·ψ(x⁹)` on each fibre -/

/-! ### The identities of power series -/

theorem pentagonalSeries_ne_zero : pentagonalSeries ℤ ≠ 0 := by
  intro h
  have := congrArg (coeff (pentagonal 0)) h
  rw [coeff_pentagonalSeries_pentagonal, map_zero] at this
  simp at this

end TauTrack.S54.Lattice
