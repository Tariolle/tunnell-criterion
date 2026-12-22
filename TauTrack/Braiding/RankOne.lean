
import TauTrack.Braiding.Milgram
import TauTrack.Braiding.Cocycle
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
import Backport.Patch.Mathlib.Algebra.Star.Module
import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
import Backport.Patch.Mathlib.Data.Matrix.Basic
import Backport.Patch.Mathlib.GroupTheory.Index
import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic


/-!
TauCeti's `rankOne (2N)` is the even lattice `ℤ` with `x ↦ 2Nx²`. Its discriminant form
(`rankOneModule`) is `ℤ/2N` with `q(μ) = μ²/4N`.

* **Gauss sum.** `∑_{μ mod 2N} e(μ²/4N)` (`rankOneModule_gaussSum_eq_sum`) is
  `√(2N) · e(1/8)` (`rankOneModule_gaussSum_eq_signature`, TauCeti's Milgram for rank one). It
  is `√N` times the semion's (`rankOneModule_gaussSum_eq_sqrt_mul_semion`), so `(1 + i)√N`
  (`rankOneModule_gaussSum_eq`).
* **No braiding over the standard associator** has this form (`not_exists_braiding_rankOneModule`):
  bilinearity forces `(R^{gg})^{2N} = 1`, but `e(1/4N)^{2N} = −1`.
* **The braiding over the carry cocycle.** `rankOneBraiding` is `cyclicBraiding` at
  `ζ = e(1/4N)`: `c(a, b) = e(ab/4N)` with associator `ω(a, b, c) = (−1)^{a · carry(b, c)}`. Its
  self-braiding is `e(μ²/4N)` (`rankOneBraiding_self`), and its Gauss sum is that of `⟨2N⟩`
  (`rankOneBraiding_gaussSum`), with central charge `1`
  (`rankOneBraiding_gaussSum_eq_signature`).

`Braiding/RankOneSiegel.lean` identifies the same Gauss sum with `gauss4N N 1` of the plus-space
files.
-/

namespace TauTrack.Braiding

open TauCeti TauCeti.IntegralLattice

variable (N : ℕ) [NeZero N]

/-- The discriminant form of the rank-one lattice `⟨2N⟩`: TauCeti's `rankOne (2N)`. -/
noncomputable abbrev rankOneModule : FiniteQuadraticModule :=
  (rankOne (2 * (N : ℤ))).discriminantQuadraticModule (isEven_rankOne_two_mul N)

/-- **`⟨2N⟩` has central charge `1`.** The Gauss sum of its discriminant form is
`√(2N) · e(1/8)` (Milgram for rank one, in TauCeti). -/
theorem rankOneModule_gaussSum_eq_signature :
    (rankOneModule N).gaussSum = √(2 * N : ℝ) * expCircle (ZMod.toRatAddCircle 8 1) := by
  rw [(isNondegenerate_discriminantQuadraticModule _ _).gaussSum_eq,
    gaussSign_discriminantQuadraticModule_rankOne]
  have hN : (N : ℤ).sign = 1 :=
    Int.sign_eq_one_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have hc : Nat.card (rankOneModule N).carrier = 2 * N := by
    change Nat.card (rankOne (2 * (N : ℤ))).DiscriminantGroup = _
    rw [natCard_rankOne_discriminantGroup]
    omega
  rw [hN, hc]
  push_cast
  rfl

/-- **The Gauss sum of `⟨2N⟩` is `√N` times the semion's.** Both forms have Gauss-sum invariant
`1`; the order of the group grows from `2` to `2N`. -/
theorem rankOneModule_gaussSum_eq_sqrt_mul_semion :
    (rankOneModule N).gaussSum = √(N : ℝ) * (twoBraiding unitI unitI_pow_four).gaussSum := by
  rw [rankOneModule_gaussSum_eq_signature, semion_gaussSum_eq_signature,
    Real.sqrt_mul zero_le_two]
  push_cast
  ring

/-- The Gauss sum of `⟨2N⟩` is `(1 + i)√N` (TauCeti proves this inside `Milgram.lean`, as the
private base case of its induction). -/
theorem rankOneModule_gaussSum_eq :
    (rankOneModule N).gaussSum = (1 + Complex.I) * √(N : ℝ) := by
  rw [rankOneModule_gaussSum_eq_sqrt_mul_semion, semion_gaussSum_eq, mul_comm]

/-- **The Gauss sum of `⟨2N⟩`, written out:** `∑_{μ mod 2N} e(μ²/4N)`. The class `μ • g` of the
dual generator `g = 1/2N` runs over the discriminant group, and `q(μ • g) = μ²/4N`. -/
theorem rankOneModule_gaussSum_eq_sum :
    (rankOneModule N).gaussSum = ∑ μ : ZMod (2 * N),
      Complex.exp (2 * Real.pi * Complex.I * ((μ.val : ℂ) ^ 2 / (4 * N))) := by
  have hn : (2 * (N : ℤ)).natAbs = 2 * N := by omega
  let φ : ZMod (2 * N) → (rankOne (2 * (N : ℤ))).DiscriminantGroup :=
    fun μ ↦ ((μ.val : ℕ) : ℤ) • rankOneClass (2 * (N : ℤ))
  let inst : Fintype (rankOne (2 * (N : ℤ))).DiscriminantGroup := Fintype.ofFinite _
  have hφ : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨fun μ ν hμν ↦ ?_, ?_⟩
    · have h := congrArg (rankOneDiscriminantEquiv (2 * (N : ℤ))) hμν
      simp only [φ, rankOneDiscriminantEquiv_zsmul_rankOneClass, Int.cast_natCast] at h
      have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
      rw [hn, Nat.mod_eq_of_lt (ZMod.val_lt μ), Nat.mod_eq_of_lt (ZMod.val_lt ν)] at h'
      exact ZMod.val_injective _ h'
    · rw [ZMod.card, ← Nat.card_eq_fintype_card, natCard_rankOne_discriminantGroup, hn]
  rw [@FiniteQuadraticModule.gaussSum_eq_sum _ inst]
  refine (Fintype.sum_bijective φ hφ _ _ fun μ ↦ ?_).symm
  rw [discriminantQuadraticModule_quadratic,
    discriminantQuadraticMap_zsmul_rankOneClass _ (even_two_mul _), expCircle_coe]
  push_cast
  ring_nf

end TauTrack.Braiding
