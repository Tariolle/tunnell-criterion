/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.RingTheory.Unramified.Locus
public import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import TauCeti.Algebra.Squarefree
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.NumberTheory.RamificationInertia.Splitting
import TauCeti.RingTheory.Ideal.PrimesOver
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.Data.EReal.Basic
public import Backport.Patch.Mathlib.RingTheory.DedekindDomain.Different
public import Backport.Patch.Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
Let `M / K` be a finite Galois extension of number fields with group `G`, let `E` be an
intermediate field, and let `𝔭` be a prime of `𝓞 K`. Say that `𝔭` *splits completely* in `E`
when it has `[E : K]` primes above it in `𝓞 E`. This file proves

* `𝔭` splits completely in `E` exactly when every decomposition group `D(Q) ≤ G`, for `Q` a prime
  of `𝓞 M` above `𝔭`, fixes `E` pointwise;
* `𝔭` is unramified in `E` exactly when every inertia group `I(Q)` fixes `E` pointwise.

Both conditions are about the fixing subgroup of `E`, and the Galois correspondence turns a join
of fields into a meet of fixing subgroups. So both properties pass to composita: `𝔭` splits
completely (or is unramified) in `E₁ ⊔ E₂` exactly when it does in `E₁` and in `E₂`, and likewise
for an arbitrary join. Conjugating `E` by `σ ∈ G` conjugates its fixing subgroup, while the
decomposition and inertia groups over `𝔭` are permuted among themselves by the same conjugation;
so neither property changes. As the normal closure of `E` in `M` is the join of the conjugates of
`E`, the prime `𝔭` splits completely (or is unramified) in `E` exactly when it does in the normal
closure. When `M` is itself the normal closure of `E`, this compares `E` with `M` directly.

The normal closure of a finite extension `X / K` inside an arbitrary normal extension `Ω / K`
(for instance a separable closure of `K`) is a finite Galois extension of `K` that need not be
given in advance. Within it, the normal closure of `X` is the whole field, the compositum of the
images of the `K`-embeddings of `X`, and each image is `K`-isomorphic to `X`. So a prime is
unramified in `X` exactly when it is unramified in the normal closure of `X` in `Ω`.

The decomposition-group criterion rests on the local degree formula
`e(Q ∩ E / 𝔭) f(Q ∩ E / 𝔭) = [D(Q) : D(Q) ∩ Gal(M/E)]`, together with the non-Galois count
criterion "`[E : K]` primes above `𝔭` exactly when `e = f = 1` at each". The inertia-group
criterion rests likewise on `e(Q ∩ E / 𝔭) = [I(Q) : I(Q) ∩ Gal(M/E)]`.

* `Ideal.ncard_primesOver_eq_finrank_iff_forall_stabilizer_le`: `𝔭` splits completely in `E`
  iff every decomposition group above `𝔭` lies in `Gal(M/E)`.
* `Ideal.ncard_primesOver_eq_finrank_iff_forall_stabilizer_eq_bot`: `𝔭` splits completely in `M`
  iff every decomposition group above `𝔭` is trivial.
* `Ideal.ncard_primesOver_sup_eq_finrank_iff`, `Ideal.ncard_primesOver_iSup_eq_finrank_iff`:
  complete splitting in a compositum.
* `Ideal.ncard_primesOver_map_eq_finrank_iff`: complete splitting in a conjugate field.
* `Ideal.ncard_primesOver_normalClosure_eq_finrank_iff`: `𝔭` splits completely in `E` iff it
  splits completely in the normal closure of `E`.
* `Ideal.ncard_primesOver_eq_finrank_iff_of_normalClosure_eq_top`: the same, when `M` is the
  normal closure of `E`.
* `Ideal.ncard_primesOver_span_eq_finrank_iff_forall_stabilizer_le`: a rational prime splits
  completely in a number field `F` embedded in a Galois extension `N / ℚ` iff every decomposition
  group above it fixes `F`.
* `Ideal.isUnramifiedIn_iff_forall_inertia_le`: `𝔭` is unramified in `E` iff every inertia group
  above `𝔭` lies in `Gal(M/E)`.
* `Ideal.isUnramifiedIn_sup_iff`, `Ideal.isUnramifiedIn_iSup_iff`,
  `Ideal.isUnramifiedIn_map_iff`, `Ideal.isUnramifiedIn_normalClosure_iff`: the same four
  consequences for unramifiedness.
* `Ideal.isUnramifiedIn_normalClosure_iff_of_normal`: `𝔭` is unramified in a finite extension
  `X` of `K` iff it is unramified in the normal closure of `X` in a normal extension of `K`.

* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Chapter I, §9, Exercise 4.
-/

public section

open IntermediateField Module

open scoped NumberField Pointwise

namespace Ideal

variable {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M]
  [Algebra K M] [IsGalois K M]

/-! ### Complete splitting -/

/-! ### Unramifiedness -/

/-- **Unramifiedness through inertia groups.** For `M / K` Galois and `E` an intermediate field,
an ideal `p` of `𝓞 K` is unramified in `E` exactly when the inertia group of every prime of `𝓞 M`
above `p` fixes `E` pointwise. -/
theorem isUnramifiedIn_iff_forall_inertia_le (p : Ideal (𝓞 K)) (E : IntermediateField K M) :
    Algebra.IsUnramifiedIn (𝓞 E) p ↔
      ∀ Q ∈ p.primesOver (𝓞 M), Q.inertia (M ≃ₐ[K] M) ≤ E.fixingSubgroup := by
  obtain ⟨H, rfl⟩ : ∃ H, fixedField H = E := ⟨_, IsGalois.fixedField_fixingSubgroup E⟩
  rw [fixingSubgroup_fixedField, Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  -- at each prime, `e = 1` says the index `[I(Q) : I(Q) ∩ H]` is one
  simp_rw [← Subgroup.relIndex_eq_one]
  refine ⟨fun h Q hQ ↦ ?_, fun h P _ hP ↦ ?_⟩
  · have := hQ.1
    rw [← ramificationIdx_under_fixedField_eq_relIndex]
    have : Q.under (𝓞 ↥(fixedField H)) ∈ p.primesOver (𝓞 ↥(fixedField H)) := by
      exact ⟨inferInstance, ⟨by rw [under_under]; exact hQ.2.over⟩⟩
    exact h _ this.2
  · have : P.IsPrime := inferInstance
    have : P.LiesOver p := hP
    obtain ⟨⟨Q, hQprime, hQover⟩⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 M)))
    have : Q.IsPrime := hQprime
    have : Q.LiesOver P := hQover
    rw [← (over_def Q P).symm]
    rw [ramificationIdx_under_fixedField_eq_relIndex]
    exact h Q ⟨inferInstance, LiesOver.trans Q P p⟩

/-- **Unramifiedness in an arbitrary compositum.** An ideal `p` of `𝓞 K` is unramified in
`⨆ i, E i` exactly when it is unramified in every `E i`. -/
theorem isUnramifiedIn_iSup_iff (p : Ideal (𝓞 K)) {ι : Sort*} (E : ι → IntermediateField K M) :
    Algebra.IsUnramifiedIn (𝓞 ↥(⨆ i, E i)) p ↔ ∀ i, Algebra.IsUnramifiedIn (𝓞 (E i)) p := by
  simp only [isUnramifiedIn_iff_forall_inertia_le, fixingSubgroup_iSup, le_iInf_iff]
  exact ⟨fun h i Q hQ ↦ h Q hQ i, fun h Q hQ i ↦ h i Q hQ⟩

/-! ### Normal closures in a normal extension -/

section NormalAmbient

variable {X Ω : Type*} [Field X] [Algebra K X] [FiniteDimensional K X] [Field Ω] [Algebra K Ω]
  [Normal K Ω]

end NormalAmbient

end Ideal
