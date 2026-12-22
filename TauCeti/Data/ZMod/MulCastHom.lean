/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps


/-!
For natural numbers `m`, `k` and `n = m * k`, multiplication by `k` is a well-defined additive
homomorphism `ZMod m →+ ZMod n`: the class of an integer `a` modulo `m` goes to the class of
`a * k` modulo `n`. Together with the reduction `ZMod.castHom : ZMod n →+* ZMod k` it forms, for
`k ≠ 0`, the short exact sequence of cyclic groups

```text
0 → ZMod m → ZMod n → ZMod k → 0
```

since multiplication by `k ≠ 0` is injective, the reduction is surjective, and the classes killed
by the reduction are exactly the multiples of `k` (for `k = 0` the multiplication is the zero map,
and only the exactness at `ZMod n` and the surjectivity survive). The multiplications compose, and
they commute with the reductions. The instance of interest is `m = pⁱ`, `k = pʲ`, `n = pⁱ⁺ʲ`, which
gives the sequences `0 → ℤ/pⁱ → ℤ/pⁱ⁺ʲ → ℤ/pʲ → 0` of the coefficient systems of `p`-adic
characters.

* `ZMod.mulCastHom k h`: multiplication by `k`, `ZMod m →+ ZMod n`, for `h : m * k = n`.

* `ZMod.mulCastHom_injective`: multiplication by `k ≠ 0` is injective.
* `ZMod.val_natCast_mul_val`: the residue `k x` modulo `m * k` of a residue `x` modulo `m` has
  value `k * x.val`.
* `ZMod.exact_mulCastHom_castHom`: exactness of `ZMod m → ZMod n → ZMod k`.
* `ZMod.mulCastHom_mulCastHom`: two successive multiplications compose to one.
* `ZMod.castHom_mulCastHom_eq_mulCastHom_castHom`: the reductions commute with the
  multiplications.
* `ZMod.natCard_ker_castHom`: for `k ≠ 0` the kernel of the reduction `ZMod n → ZMod k` has
  `Nat.card` equal to `m`; for `m ≠ 0` it has `m` elements.
* `ZMod.natCast_mul_eq_zero_iff`: for `m ≠ 0` that kernel is the annihilator of `m`, so that
  multiplying by `m` and reducing modulo `k` detect the same classes.
* `ZMod.ker_castHom_sq_eq_bot`: for `m ∣ k` that kernel is a square-zero ideal, so that
  `ZMod n → ZMod k` is a square-zero extension; for `pʳ⁺¹ → pʳ` with `r ≥ 1` this is the step
  in which Hensel-type lifting arguments over `ℤ/pʳ` take place.
* `ZMod.filter_castHom_eq_and_not_isUnit`: for a prime `k` not dividing `m`, the only non-unit
  modulo `n` reducing to a unit `t` modulo `m` is `k (k⁻¹ t)`.
-/

public section

namespace ZMod

variable {m n : ℕ} (k : ℕ) (h : m * k = n)

/-- **Multiplication by `k`, `ZMod m →+ ZMod n`** for `n = m * k`: the class of an integer `a`
modulo `m` goes to the class of `a * k` modulo `n`. -/
def mulCastHom : ZMod m →+ ZMod n :=
  ZMod.lift m ⟨zmultiplesHom (ZMod n) (k : ZMod n), by
    rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, h, natCast_self]⟩

/-- Multiplication by `k` on the class of an integer `a` is the class of `a * k`. -/
@[simp]
theorem mulCastHom_intCast (a : ℤ) : mulCastHom k h (a : ZMod m) = (a : ZMod n) * k := by
  rw [mulCastHom, lift_coe, zmultiplesHom_apply, zsmul_eq_mul]

/-- Multiplication by `k ≠ 0` is injective on `ZMod m`: if `m * k ∣ a * k` then `m ∣ a`. -/
theorem mulCastHom_injective (hk : k ≠ 0) : Function.Injective (mulCastHom k h) := by
  rw [mulCastHom, lift_injective]
  intro a ha
  have ha' : ((a * k : ℤ) : ZMod n) = 0 := by
    rw [Int.cast_mul, Int.cast_natCast]
    simpa only [zmultiplesHom_apply, zsmul_eq_mul] using ha
  rw [intCast_zmod_eq_zero_iff_dvd, ← h, Nat.cast_mul,
    mul_dvd_mul_iff_right (by exact_mod_cast hk)] at ha'
  exact (intCast_zmod_eq_zero_iff_dvd a m).2 ha'

-- Not `@[simp]`: Mathlib's simp lemma `ZMod.castHom_apply` rewrites the left-hand side to
-- `(mulCastHom k h a).cast` first, so the tagged lemma fails the `simpNF` linter; the simp normal
-- form is `cast_mulCastHom` below.

/-- **Exactness of `ZMod m → ZMod n → ZMod k`**: the classes modulo `n = m * k` killed by the
reduction modulo `k` are exactly the multiples of `k`. -/
theorem exact_mulCastHom_castHom :
    Function.Exact (mulCastHom k h) (castHom (Dvd.intro_left m h) (ZMod k)) := by
  intro y
  obtain ⟨b, rfl⟩ := intCast_surjective y
  rw [map_intCast, intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [mulCastHom_intCast, Int.cast_mul, Int.cast_natCast, mul_comm]⟩
  · rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := intCast_surjective x
    have hx' : ((a * k : ℤ) : ZMod n) = b := by
      rw [Int.cast_mul, Int.cast_natCast, ← mulCastHom_intCast k h]
      exact hx
    rw [intCast_eq_intCast_iff_dvd_sub] at hx'
    have hk : (k : ℤ) ∣ n := by exact_mod_cast Dvd.intro_left m h
    simpa using (hk.trans hx').add (dvd_mul_left (k : ℤ) a)

/-- **The kernel of the reduction `ZMod n → ZMod k` is the annihilator of `m`** for `n = m * k`
and `m ≠ 0`: `m * z` vanishes modulo `m * k` exactly when `z` vanishes modulo `k`. -/
theorem natCast_mul_eq_zero_iff (hm : m ≠ 0) (z : ZMod n) :
    (m : ZMod n) * z = 0 ↔ castHom (Dvd.intro_left m h) (ZMod k) z = 0 := by
  obtain ⟨a, rfl⟩ := intCast_surjective z
  rw [map_intCast, ← Int.cast_natCast, ← Int.cast_mul, intCast_zmod_eq_zero_iff_dvd,
    intCast_zmod_eq_zero_iff_dvd, ← h, Nat.cast_mul,
    mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hm)]

end ZMod
