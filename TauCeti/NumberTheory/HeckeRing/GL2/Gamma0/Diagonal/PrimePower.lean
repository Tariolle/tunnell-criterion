/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, Claude
-/
module

public import TauCeti.NumberTheory.HeckeRing.Associativity
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Elem
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.AtkinLehner
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Order.Fin.Basic


/-!
This file builds the two generating classes of the Hecke ring `R(Γ₀(N), Δ₀(N))` on top of the
general diagonal element `diagElemGamma0` from `Diagonal/Elem.lean`, together with the family
the Diamond–Shurman recurrence assembles.

The two generators specialise that element: `heckeTGeneratorGamma0 p` at `![1, p]` and
`heckeTScalarGamma0 p` at `![p, p]`. The iterated family `heckeTGeneratorRecGamma0 p r`
satisfies `T₀ = 1`, `T₁ = T_p` and

`T_{r+2} = T_p · T_{r+1} − (p · S_p) · T_r`,

which when `p` shares a factor with the level degenerates to `T_r = T_p^r`, the scalar term
having vanished.

Every declaration here is stated for an arbitrary natural `p`, and the names say so: they
follow `heckeTDiag`/`heckeTScalar`/`heckeT` at level one (`GL2/Basic.lean`), none of which
asks `Nat.Prime` either. The elements *are* the classical `T_p` and `T_{p^r}` of `Γ₀(N)`
exactly when `p` is prime — that is the intended reading, and the recurrence is chosen to
match it — but nothing below assumes it, so nothing below is named for it.

The composite element assembled over a prime factorisation is not built here; this file
supplies the generators it needs, and the per-prime product formula they satisfy.

* `HeckeRing.GL2.heckeTGeneratorGamma0`: the generator `Γ₀(N)·diag(1, p)·Γ₀(N)`.
* `HeckeRing.GL2.heckeTScalarGamma0`: the scalar generator `Γ₀(N)·diag(p, p)·Γ₀(N)`, or `0`.
* `HeckeRing.GL2.heckeTGeneratorRecGamma0`: the family the recurrence generates.

* `HeckeRing.GL2.heckeTGeneratorRecGamma0_succ_succ`: the recurrence, as a rewriting rule.
* `HeckeRing.GL2.heckeTGeneratorRecGamma0_eq_generator_pow_of_not_coprime`: when `p` shares a
  factor with the level, the recurrence degenerates to a power of the generator.
* `HeckeRing.GL2.heckeTGeneratorRecGamma0_mul`: **Shimura, Theorem 3.24(3)** at level `Γ₀(N)`,
  the per-prime product formula `T_{p^r} · T_{p^s} = ∑_{i ≤ r} pⁱ · S_pⁱ · T_{p^{r+s−2i}}`
  for `r ≤ s`.

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.3.
* Diamond–Shurman, *A first course in modular forms*, §5.3 — the prime-power recurrence
  `T_{p^{r+1}} = T_p T_{p^r} − p^{k−1}⟨p⟩ T_{p^{r−1}}` this file's `heckeTGeneratorRecGamma0`
  transcribes to the ring.
* Ported from [AINTLIB](https://github.com/CBirkbeck/AINTLIB) commit
  `2baa76f742bdb4fb8ee323fabba41203bd390e08`, Apache-2.0, Chris Birkbeck,
  `LeanModularForms/HeckeRIngs/GL2/Unified/Gamma0RingDn.lean`, declarations `heckeRingDp`,
  `heckeRingSpp`, `heckeRingSpp_of_not_coprime`, `heckeRingDppow`, `heckeRingDppow_zero`,
  `heckeRingDppow_one`, `heckeRingDppow_succ_succ`, `heckeRingDppow_eq_pow_of_not_coprime`
  and `heckeRingDppow_mul`. Four hypotheses of the source are dropped here: the generator no
  longer asks `0 < p`, and none of the scalar generator, the iterated family and the product
  formula asks `Nat.Prime p` — none is needed to define the elements, to prove the recurrence,
  or to derive the product formula from it, and carrying them would force every consumer to
  supply a primality proof for a statement that does not use it. The names follow this
  namespace's `heckeT*` family rather than the source's `heckeRing*`, and drop the source's
  `p`/`prime` vocabulary along with the hypothesis it stood for.
-/

public section

open Matrix Matrix.SpecialLinearGroup HeckeRing.GLn CongruenceSubgroup

open scoped Pointwise MatrixGroups HeckeCosetModule

namespace HeckeRing.GL2

variable (N : ℕ)

/-- The diagonal generator of the `Γ₀(N)` Hecke ring: for `0 < p` the class of
`Γ₀(N)·diag(1, p)·Γ₀(N)`, including when `p` shares a factor with the level, and `0` at
`p = 0`. At a prime `p` this is the classical `T_p`.

No coprimality is asked of `p`: the head entry of `![1, p]` is `1`, which is coprime to every
level, so only positivity can send this to the junk branch, and it does exactly at `p = 0`
(`heckeTGeneratorGamma0_zero`). No consumer needs `0 < p` as a hypothesis, so it is not
imposed on the definition. -/
noncomputable def heckeTGeneratorGamma0 (p : ℕ) : 𝕋 (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ℤ :=
  diagElemGamma0 N ![1, p]

/-- The diagonal generator as a `single`. The guard has two halves: coprimality is discharged
outright by `Nat.coprime_one_left`, since the head entry of `![1, p]` is `1`, and the supplied
`0 < p` discharges positivity — so past that hypothesis this is the class of the double coset.
Named `_eq_single` rather than `_def` because it states the two-level unfolding, not the
definition; `heckeTGeneratorGamma0_def` below is the actual defining equation. -/
lemma heckeTGeneratorGamma0_eq_single {p : ℕ} (hp : 0 < p) :
    heckeTGeneratorGamma0 N p =
      HeckeCosetModule.single ℤ
        (diagCosetGamma0 N ![1, p] fun _ ↦ Nat.coprime_one_left N) 1 :=
  diagElemGamma0_of_pos_of_coprime N (by intro i; fin_cases i <;> simp [hp])
    (Nat.coprime_one_left N)

-- `[NeZero N]` enters only here: the recurrence multiplies in the Hecke ring, and the
-- `IsHeckeTriple` instance behind `*` needs it. Everything above builds `single`, `0` and `1`
-- only, so it is deliberately not carried by those declarations.
variable [NeZero N]

-- `heckeTGeneratorRecGamma0` is given by pattern matching, so its three defining equations are
-- compiler-generated equation lemmas; `rw [heckeTGeneratorRecGamma0]` is what applies them.
-- That is a different mechanism from the `_def` lemmas above, which are `(rfl)` against a
-- non-recursive sealed body — sealing is not what rules `rfl` out here.

/-! ## The product formula

`heckeTGeneratorRecGamma0` is a two-term linear recurrence with `D = T_p` and `S = p · S_p`, so
a product of two of its terms is an instance of `TauCeti.linearRec₂_mul_eq_sum_pow_mul`. That is
the route `heckeT_prime_pow_mul` already takes at level one (`GL2/Recurrence.lean`); the only
input beyond the recurrence is that `D` and `S` commute. -/

end HeckeRing.GL2
