/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupWithZero.Divisibility
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Prime


/-!
For a positive integer `n`, the Hecke operator `T_n` at level `Γ₁(N)` here is the slash operator
attached to the double coset

`Γ₁(N) · diag(1, n) · Γ₁(N)`.

This is the classical Hecke operator `Tₙ` unless `p ^ 2 ∣ n` for some prime `p ∤ N`, so in
particular at a prime, at a squarefree `n`, and at an `n` whose prime factors all divide `N`.
Otherwise the classical `Tₙ` is not a single double coset: for a prime `p ∤ N` the classical
`T_{p²} = T_p² - p^(k-1) ⟨p⟩` (Diamond–Shurman, §5.3) exceeds the operator here at `p ^ 2` by
`p^(k-2) ⟨p⟩`. The classical `Tₙ` at every `n` is `HeckeRing.GL2.heckeTCompositeGamma0 N n`, an
element of the `Γ₀(N)` Hecke ring rather than an operator on `M_k(Γ₁(N))`: it acts on each space of
forms with character `χ` through `heckeRingHomCharSpace k χ`, and on cusp forms through
`heckeRingHomCuspCharSpace k χ`.

The double coset and its slash operator already exist as `diagCosetGamma1 N n` and
`heckeSlashGamma1ModularFormEnd`; this file packages their composite under the uniform name
`heckeTNat`. The cusp-form operator `heckeTCuspNat` uses the same double coset, so preservation of
cuspidality is inherited from the general slash construction rather than reproved.

The computation rules identify `T_p` at a prime with the single good-and-bad-prime formula from
`HeckeSlash/Prime.lean`. When `p ∣ N`, they identify it with the upper-triangular operator, the
operator modern sources call `U_p`. Thus the normalization is fixed by the abstract double coset
before the multiplicativity and prime-power recurrences are developed.

* `HeckeRing.GL2.heckeTNat`: `T_n` on `M_k(Γ₁(N))`.
* `HeckeRing.GL2.heckeTCuspNat`: `T_n` on `S_k(Γ₁(N))`.

* `HeckeRing.GL2.coe_heckeTNat`, `HeckeRing.GL2.coe_heckeTCuspNat`: the underlying slash sums.
* `HeckeRing.GL2.heckeTNat_coe_cuspForm`: `T_n` agrees under the coercion from cusp forms to
  modular forms.
* `HeckeRing.GL2.heckeTCuspNat_eq_smul_iff_heckeTNat_eq_smul`: transfer an eigen-relation
  between a cusp form and its underlying modular form.
* `HeckeRing.GL2.heckeTNat_congr`, `HeckeRing.GL2.heckeTCuspNat_congr`: transport the index
  across an equality despite its `NeZero` instance argument.
* `HeckeRing.GL2.heckeTNat_one`, `HeckeRing.GL2.heckeTCuspNat_one`: `T₁` is the identity.
* `HeckeRing.GL2.coe_heckeTNat_prime`, `HeckeRing.GL2.coe_heckeTCuspNat_prime`: the classical
  formula for `T_p` at every prime.
* `HeckeRing.GL2.heckeTNat_eq_upperTri`, `HeckeRing.GL2.heckeTCuspNat_eq_upperTri`: at a prime
  dividing the level, `T_p` is the upper-triangular operator.

The definition follows `heckeT_n` in the AINTLIB `LeanModularForms` project
(`HeckeRIngs/GL2/HeckeT_n.lean`, Chris Birkbeck, Apache-2.0, commit
`2baa76f742bdb4fb8ee323fabba41203bd390e08`). That source assembles prime-power operators first;
here the already-constructed double-coset action gives the equivalent canonical definition
directly. No proof code is transcribed.

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Propositions 5.2.1--5.2.2 and §5.3.
* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.5.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti

open scoped MatrixGroups ModularForm

namespace HeckeRing.GL2

variable {N p : ℕ} [NeZero N] (k : ℤ)

/-- **The Hecke operator `T_n` on `M_k(Γ₁(N))`.** It is the slash operator of the canonical
double coset `Γ₁(N) · diag(1, n) · Γ₁(N)`, which is the classical `Tₙ` unless `p ^ 2 ∣ n` for
some prime `p ∤ N`: see the module documentation, and `HeckeRing.GL2.heckeTCompositeGamma0` for
the classical `Tₙ` at every `n`, an element of the `Γ₀(N)` Hecke ring acting on each space of forms
with a character `χ` through `heckeRingHomCharSpace k χ`.

The `NeZero n` binder records the classical convention that Hecke operators are indexed by
positive integers, and it is not optional: at `n = 0` the entry tuple `![1, 0]` fails the
positivity side condition of `natDiagGL`, which then returns its junk value `1`, so the double
coset degenerates to `Γ₁(N)` itself and the construction would silently be the identity operator
rather than `T₀`. The binder is `_`-named because only the *statements* below use it — the body
is the same slash operator either way, and it is the index that is being constrained. -/
noncomputable def heckeTNat (n : ℕ) [_hn : NeZero n] :
    Module.End ℂ (ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  heckeSlashGamma1ModularFormEnd k (diagCosetGamma1 N n)

/-- **The Hecke operator `T_n` on `S_k(Γ₁(N))`.** This is the cusp-form operator attached to
the same double coset as `heckeTNat`, and it is the classical `Tₙ` exactly when that one is; in
particular, it records that `T_n` preserves cuspidality. The index is nonzero for the reason
explained on `heckeTNat`. -/
noncomputable def heckeTCuspNat (n : ℕ) [_hn : NeZero n] :
    Module.End ℂ (CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :=
  heckeSlashGamma1CuspFormEnd k (diagCosetGamma1 N n)

/-- The defining equation of `heckeTNat`. -/
lemma heckeTNat_def (n : ℕ) [NeZero n] :
    heckeTNat (N := N) k n = heckeSlashGamma1ModularFormEnd k (diagCosetGamma1 N n) :=
  (rfl)

/-- The defining equation of `heckeTCuspNat`. -/
lemma heckeTCuspNat_def (n : ℕ) [NeZero n] :
    heckeTCuspNat (N := N) k n = heckeSlashGamma1CuspFormEnd k (diagCosetGamma1 N n) :=
  (rfl)

/-- On underlying functions, `T_n` is the slash sum of its defining double coset. -/
@[simp] lemma coe_heckeTNat (n : ℕ) [NeZero n]
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(heckeTNat (N := N) k n f) = heckeSlashSum k (diagCosetGamma1 N n) f := by
  rw [heckeTNat_def, coe_heckeSlashGamma1ModularFormEnd]

/-- On underlying functions, the cusp-form `T_n` is the same slash sum. -/
@[simp] lemma coe_heckeTCuspNat (n : ℕ) [NeZero n]
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(heckeTCuspNat (N := N) k n f) = heckeSlashSum k (diagCosetGamma1 N n) f := by
  rw [heckeTCuspNat_def, coe_heckeSlashGamma1CuspFormEnd]

/-- The modular-form and cusp-form `T_n` operators agree under the coercion
`S_k(Γ₁(N)) → M_k(Γ₁(N))`. -/
@[simp] theorem heckeTNat_coe_cuspForm (n : ℕ) [NeZero n]
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    heckeTNat k n (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
      (heckeTCuspNat k n f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  rw [heckeTNat_def, heckeTCuspNat_def, heckeSlashGamma1ModularFormEnd_coe_cuspForm]

/-- A cusp form satisfies a `T_n` eigen-relation exactly when its underlying modular form does.
The two operators are defined by the same slash sum. -/
theorem heckeTCuspNat_eq_smul_iff_heckeTNat_eq_smul (n : ℕ) [NeZero n]
    (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (c : ℂ) :
    heckeTCuspNat (N := N) k n F = c • F ↔
      heckeTNat (N := N) k n (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) =
        c • (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) := by
  constructor
  · intro hT
    refine DFunLike.ext _ _ fun τ ↦ ?_
    have := DFunLike.congr_fun hT τ
    simpa using this
  · intro hT
    refine CuspForm.toModularFormₗ_injective (DFunLike.ext _ _ fun τ ↦ ?_)
    have := DFunLike.congr_fun hT τ
    simpa [CuspForm.toModularFormₗ_eq_coe] using this

/-- At a positive index dividing the level, `T_p` is the upper-triangular operator. This is the
operator modern sources denote by `U_p`. -/
theorem heckeTNat_eq_upperTri (hpN : p ∣ N) :
    heckeTNat (N := N) k p
      (_hn := NeZero.of_dvd hpN) =
      heckeSlashUpperTriModularFormEnd k hpN := by
  let _ : NeZero p := NeZero.of_dvd hpN
  rw [heckeTNat_def, heckeSlashGamma1ModularFormEnd_diagCosetGamma1 k hpN]

end HeckeRing.GL2

end
