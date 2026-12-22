/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.BadPrimeCoset
import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.CoprimeRepresentative


/-!
Two elements of `Δ₀(N)` whose integral matrices have the same determinant and the same common
divisors of entries lie in the same `Γ₀(N)`-double coset. No hypothesis relating the
determinant to the level is needed; this is the form of Shimura's Proposition 3.32 in which the
double coset is read off the matrix, and it extends the coprime-determinant case
`HeckeRing.GL2.doubleCoset_SLnZ_inter_Delta0_eq_doubleCoset_Gamma0_map`.

A **primitive** witness — one no prime divides entrywise — of determinant `m` lies in the double
coset of `diag(1, m)`. Split `m = b * c` with `b = gcd (m, N ^ m)` collecting the primes shared
with the level, so that `c` is coprime to `N`. The two-sided clearing
`exists_gamma0_mul_mul_coprime_upperLeft` moves the witness inside its double coset until its
upper-left entry is coprime to `c` as well as to `N`, hence to `m`, and then Shimura's 3.33
(`mem_doubleCoset_natDiagGL_of_intWitness`) applies. In general, dividing out the gcd `d` of the
entries leaves a primitive witness; `d` is coprime to the level and central, so it can be put
back on both sides.

* `HeckeRing.GL2.mem_doubleCoset_natDiagGL_of_primitive`: a primitive witness of determinant `m`
  lies in `Γ₀(N) diag(1, m) Γ₀(N)`.
* `HeckeRing.GL2.mem_doubleCoset_of_det_eq_of_dvd_iff`: elements of `Δ₀(N)` with equal
  determinants and equal common divisors of entries share a `Γ₀(N)`-double coset.

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  Propositions 3.32 and 3.33.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GLn

open scoped MatrixGroups

namespace HeckeRing.GL2

variable (N : ℕ)

/-- **Dividing out the shared part leaves a cofactor coprime to the level.** For `m ≠ 0`, the
quotient of `m` by `gcd (m, N ^ m)` is coprime to `N`.

The exponent `m` is deliberately crude: it only has to dominate the exponent each prime carries
in `m`, and `Nat.factorization_lt` says `m` itself does. A caller splitting a determinant has
`m` to hand and nothing sharper, so a tighter exponent would only move the work. -/
private lemma coprime_div_gcd_pow {N m : ℕ} (hN : N ≠ 0) (hm : m ≠ 0) :
    Nat.Coprime (m / Nat.gcd m (N ^ m)) N := by
  have hbm : Nat.gcd m (N ^ m) ∣ m := Nat.gcd_dvd_left _ _
  have hb0 : Nat.gcd m (N ^ m) ≠ 0 := fun h ↦ hm (Nat.eq_zero_of_gcd_eq_zero_left h)
  have hc0 : m / Nat.gcd m (N ^ m) ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨hb0, Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hbm⟩
  by_contra hnc
  obtain ⟨p, hp, hpc, hpN⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  -- `p` carries at most `m` in `m` and at least `m` in `N ^ m`, so the gcd absorbs all of it
  have hle : m.factorization p ≤ (N ^ m).factorization p := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact le_trans (Nat.factorization_lt p hm).le
      (Nat.le_mul_of_pos_right _ (hp.factorization_pos_of_dvd hN hpN))
  have hzero : (m / Nat.gcd m (N ^ m)).factorization p = 0 := by
    rw [Nat.factorization_div hbm, Finsupp.tsub_apply,
      Nat.factorization_gcd hm (pow_ne_zero m hN), Finsupp.inf_apply, min_eq_left hle,
      Nat.sub_self]
  exact absurd (hp.factorization_pos_of_dvd hc0 hpc) (by omega)

/-- **Coprimality passes to a product along a split.** If `m = b * c` with `b` dividing a power
of `N`, then anything coprime to both `N` and `c` is coprime to `m`. This is how a determinant
is proved coprime to an upper-left entry after being split into its `N`-part and the rest. -/
private lemma gcd_eq_one_of_eq_mul_of_dvd_pow {x : ℤ} {N m b c : ℕ} (hbc : m = b * c)
    (hb : b ∣ N ^ m) (hxN : Int.gcd x N = 1) (hxc : Int.gcd x c = 1) : Int.gcd x m = 1 := by
  have hm : (m : ℤ) = (b : ℤ) * (c : ℤ) := by exact_mod_cast hbc
  rw [hm]
  exact Int.isCoprime_iff_gcd_eq_one.mp
    (((Int.isCoprime_iff_gcd_eq_one.mpr hxN).pow_right (n := m)).of_isCoprime_of_dvd_right
        (by exact_mod_cast hb) |>.mul_right (Int.isCoprime_iff_gcd_eq_one.mpr hxc))

/-- **A primitive witness lies in the double coset of `diag(1, m)`.** Let `x ∈ GL₂(ℚ)` have an
integral matrix `A` with `N ∣ A 1 0`, upper-left entry coprime to `N`, determinant `m`, and no
prime dividing all four entries. Then `x ∈ Γ₀(N) diag(1, m) Γ₀(N)`. -/
-- Splitting `m = b * c` with `b = gcd (m, N ^ m)` isolates the primes `m` shares with the level
-- in `b` and leaves `c` coprime to `N`. The split is uniform in `m`: the degenerate values
-- `b = 1` and `b = m` are closed by the same appeal to `gcd_eq_one_of_eq_mul_of_dvd_pow`.
theorem mem_doubleCoset_natDiagGL_of_primitive [NeZero N] (m : ℕ) (x : GL (Fin 2) ℚ)
    (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : (x : Matrix (Fin 2) (Fin 2) ℚ) = A.map (Int.cast : ℤ → ℚ))
    (hAN : (N : ℤ) ∣ A 1 0) (hAco : Int.gcd (A 0 0) N = 1)
    (hdet : (x : Matrix (Fin 2) (Fin 2) ℚ).det = (m : ℚ))
    (hprim : ∀ p : ℕ, p.Prime → ¬((p : ℤ) ∣ A 0 0 ∧ (p : ℤ) ∣ A 0 1 ∧ (p : ℤ) ∣ A 1 0 ∧
      (p : ℤ) ∣ A 1 1)) :
    x ∈ DoubleCoset.doubleCoset (natDiagGL 2 ![1, m])
      ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)) := by
  have hm_pos : 0 < m := by
    have hne := Matrix.GeneralLinearGroup.det_ne_zero x
    rw [hdet] at hne
    exact Nat.pos_of_ne_zero (by exact_mod_cast hne)
  have hbc : m = Nat.gcd m (N ^ m) * (m / Nat.gcd m (N ^ m)) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hc_pos : 0 < m / Nat.gcd m (N ^ m) := by
    refine Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.gcd_dvd_left _ _)) (Nat.pos_of_ne_zero ?_)
    exact fun h ↦ hm_pos.ne' (Nat.eq_zero_of_gcd_eq_zero_left h)
  obtain ⟨γL, γR, A', hA', hA'N, hA'Nco, hA'c⟩ :=
    exists_gamma0_mul_mul_coprime_upperLeft N x A hA hAN hAco _ hc_pos
      (coprime_div_gcd_pow (NeZero.ne N) hm_pos.ne') fun p hp _ ↦ hprim p hp
  have hdc : ((γL : GL (Fin 2) ℚ) * x * (γR : GL (Fin 2) ℚ)) ∈
      DoubleCoset.doubleCoset x ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)) :=
    DoubleCoset.mem_doubleCoset.mpr ⟨γL, γL.property, γR, γR.property, rfl⟩
  have hy := mem_doubleCoset_natDiagGL_of_intWitness N m _ A' hA' hA'N
    ((det_eq_of_mem_doubleCoset_of_le_SLnZ 2 (Gamma0_map_le_SLnZ N) (Gamma0_map_le_SLnZ N)
      hdc).trans hdet)
    (gcd_eq_one_of_eq_mul_of_dvd_pow hbc (Nat.gcd_dvd_right _ _) hA'Nco hA'c)
  rw [← DoubleCoset.doubleCoset_eq_of_mem hy, DoubleCoset.doubleCoset_eq_of_mem hdc]
  exact DoubleCoset.mem_doubleCoset_self _ _ _

end HeckeRing.GL2
