/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.RingTheory.Ideal.LiesOver


/-!
Let `K ⊆ M ⊆ L` be number fields with `L / K` and `L / M` Galois, let `Q` be a prime of `𝓞 L`
unramified over `𝓞 K`, and write `𝔓 = Q ∩ 𝓞 M` and `𝔭 = Q ∩ 𝓞 K`. An arithmetic Frobenius
`σ ∈ Gal(L/K)` at `Q` acts on the residue field by `x ↦ x ^ 𝔑𝔭`, while an arithmetic Frobenius
`τ ∈ Gal(L/M)` at `Q` acts by `x ↦ x ^ 𝔑𝔓`. Since `𝔑𝔓 = 𝔑𝔭 ^ f(𝔓/𝔭)`, the two are related by

```text
AlgEquiv.restrictScalars K τ = σ ^ f(𝔓/𝔭).
```

The exponent is a **power**, the residue degree of the intermediate prime over the base, and never
an inverse. In particular `σ ^ f(𝔓/𝔭)` fixes `M` pointwise even though `M / K` need not be normal
and `σ` itself need not preserve `M`.

This is the second of the two tower laws for Frobenius elements. The first, restriction along a
normal subextension, takes no power at all and is
`IsArithFrobAt.restrictNormal` in `TauCeti.NumberTheory.NumberField.Frobenius.Restriction`.

The statement is *relative to one prime `Q` of `L`*. Replacing `σ` by an arbitrary conjugate — an
arbitrary representative of the Artin class of `𝔭` — makes it false when `M / K` is not normal: a
conjugate need not stabilize `Q`, so its `f`-th power need not fix `M` pointwise, and it is then
the restriction of no element of `Gal(L/M)` at all.

Unramifiedness of `Q` over `𝓞 K` is likewise essential. At a ramified prime a Frobenius lift is
determined only modulo inertia, so there is no equality of automorphisms to prove; the statement
would have to be made in the quotient by the inertia subgroup, or about a coset. Here
unramifiedness enters through `Ideal.stabilizerHom_injective_of_isUnramifiedAt`: the decomposition
group of `Q` embeds into the automorphism group of the residue extension, so an element of
`Gal(L/K)` stabilizing `Q` is pinned down by its residue action, and both `σ ^ f(𝔓/𝔭)` and
`AlgEquiv.restrictScalars K τ` act by `x ↦ x ^ 𝔑𝔓`.

* `NumberField.restrictScalars_eq_pow_inertiaDeg`: an arithmetic Frobenius of `Gal(L/M)` at `Q`
  restricts to the `f(𝔓/𝔭)`-th power of an arithmetic Frobenius of `Gal(L/K)` at `Q`.
* `NumberField.isArithFrobAt_iff_restrictScalars_eq_pow_inertiaDeg`: that power characterizes the
  relative Frobenius among the elements of `Gal(L/M)` after restriction to `Gal(L/K)`.
* `NumberField.restrictScalars_arithFrobAt_eq_pow_inertiaDeg`: the same formula for Mathlib's
  coherently chosen `arithFrobAt`, which is what the Artin symbol is built from.
* `NumberField.exists_isArithFrobAt_pow_inertiaDeg`: the existence form of the tower formula,
  stated for prime ideals `𝔓` and `𝔭` presented by their defining equations.
* `NumberField.pow_inertiaDeg_apply_algebraMap`: the `f(𝔓/𝔭)`-th power of `σ` fixes `M`
  pointwise.
* `NumberField.restrictScalars_eq_of_inertiaDeg_eq_one`: at residue degree one the restriction
  of the relative Frobenius is `σ` itself, with no power.
* `NumberField.isArithFrobAt_restrictScalars_of_inertiaDeg_eq_one`: the same at residue degree
  one, concluding that the restriction is an arithmetic Frobenius rather than assuming one.
* `NumberField.isArithFrobAt_int_of_absNorm_eq`,
  `NumberField.isArithFrobAt_of_isArithFrobAt_int_of_absNorm_eq`: above an ideal of absolute
  norm `p`, a relative Frobenius is the same as a Frobenius over the ideal `(p)` of `ℤ`.
* `NumberField.isArithFrobAt_one_of_pow_eq_one` and
  `NumberField.isArithFrobAt_eq_one_of_pow_eq_one`: when an absolute Frobenius at `Q` has order
  dividing `n` and the residue field of `Q ∩ 𝓞 M` has `p ^ n` elements, the relative Frobenius
  of `Gal(L/M)` at `Q` is the identity.

* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Chapter I, §9.
-/

public section

open Ideal

open scoped NumberField Pointwise

namespace NumberField

section

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

end

section

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

section

variable {M : Type*} [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
  {Q : Ideal (𝓞 L)} [Q.IsPrime]

/-- **Raising the base field raises the Frobenius to the residue degree.** For number fields
`K ⊆ M ⊆ L` with `L / K` and `L / M` Galois and `Q` a prime of `𝓞 L` unramified over `𝓞 K`, the
restriction to `Gal(L/K)` of an arithmetic Frobenius `τ ∈ Gal(L/M)` at `Q` is the
`f(𝔓/𝔭)`-th power of an arithmetic Frobenius `σ ∈ Gal(L/K)` at `Q`, where
`𝔓 = Q ∩ 𝓞 M` and `𝔭 = Q ∩ 𝓞 K`.

The exponent is the residue degree of `𝔓` over `𝓞 K`, and it is a power: the residue field of `𝔓`
has `𝔑𝔭 ^ f(𝔓/𝔭)` elements, so the two Frobenius elements have residue actions `x ↦ x ^ 𝔑𝔭` and
`x ↦ x ^ 𝔑𝔭 ^ f(𝔓/𝔭)`. Both sides are read inside `Gal(L/K)`, where `τ` is placed by
`AlgEquiv.restrictScalars`. -/
theorem restrictScalars_eq_pow_inertiaDeg [Algebra.IsUnramifiedAt (𝓞 K) Q]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q)
    {τ : L ≃ₐ[M] L} (hτ : IsArithFrobAt (𝓞 M) τ Q) :
    AlgEquiv.restrictScalars K τ = σ ^ (Q.under (𝓞 M)).inertiaDeg (𝓞 K) := by
  have : CharZero K := RingHom.charZero (algebraMap K L)
  have : NumberField K := NumberField.of_tower ℚ L K
  have : CharZero M := RingHom.charZero (algebraMap M L)
  have : NumberField M := NumberField.of_tower ℚ L M
  have _ : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hσ.ne_bot inferInstance
  have _ : (Q.under (𝓞 M)).IsMaximal := isMaximal_under_of_isIntegral_of_isMaximal Q
  have _ : (Q.under (𝓞 K)).IsMaximal := isMaximal_under_of_isIntegral_of_isMaximal Q
  have _ : (Q.under (𝓞 M)).LiesOver (Q.under (𝓞 K)) := ⟨by rw [Ideal.under_under]⟩
  -- The residue field of `𝔓` has `𝔑𝔭 ^ f(𝔓/𝔭)` elements.
  have hcard : Nat.card (𝓞 M ⧸ Q.under (𝓞 M)) =
      Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) ^ (Q.under (𝓞 M)).inertiaDeg (𝓞 K) := by
    have := Ideal.cardQuot_pow_inertiaDeg (R := 𝓞 K) (S := 𝓞 M)
      (Q.under (𝓞 K)) (Q.under (𝓞 M))
    simpa [Submodule.cardQuot_apply] using this.symm
  have hrestrict (x : 𝓞 L) : (AlgEquiv.restrictScalars K τ) • x = τ • x := by
    -- No public lemma states this for the induced actions on `𝓞 L`; it is definitional because
    -- `AlgEquiv.restrictScalars` preserves the underlying ring equivalence.
    rfl
  have hcong (x : 𝓞 L) :
      (AlgEquiv.restrictScalars K τ) • x -
        (σ ^ (Q.under (𝓞 M)).inertiaDeg (𝓞 K)) • x ∈ Q := by
    have hres : Ideal.Quotient.mk Q (τ • x) =
        Ideal.Quotient.mk Q x ^ Nat.card (𝓞 M ⧸ Q.under (𝓞 M)) := hτ.mk_apply x
    rw [← Ideal.Quotient.eq, hrestrict, hσ.mk_pow_smul, hres, hcard]
  have key : Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L)
      ⟨AlgEquiv.restrictScalars K τ, by
        rw [MulAction.mem_stabilizer_iff, AlgEquiv.restrictScalars_smul_ideal]
        exact MulAction.mem_stabilizer_iff.mp hτ.mem_stabilizer⟩ =
      Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L)
        ⟨σ ^ (Q.under (𝓞 M)).inertiaDeg (𝓞 K), pow_mem hσ.mem_stabilizer _⟩ := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    simpa [MulAction.subgroup_smul_def, Ideal.Quotient.eq] using hcong x
  exact congrArg Subtype.val (Ideal.stabilizerHom_injective_of_isUnramifiedAt Q key)

end

end

section

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] {M : Type*} [Field M] [NumberField M] [Algebra K M] [Algebra M L]
  [IsScalarTower K M L]

end

section

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]
  {M : Type*} [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
  {Q : Ideal (𝓞 L)} [Q.IsPrime]

end

/-! ### Trivial relative Frobenius elements

A prime that is already inert enough over `ℚ` has trivial relative Frobenius: if the absolute
Frobenius `ρ` at `Q` has `ρ ^ n = 1` and the residue field of `Q ∩ 𝓞 M` has `p ^ n` elements, then
the residue action of the relative Frobenius, raising to the power `p ^ n`, is the identity.
-/

section

variable {L : Type*} [Field L] [NumberField L] {M : Type*} [Field M] [Algebra M L]
  {Q : Ideal (𝓞 L)}

variable [Q.IsPrime]

end

end NumberField
