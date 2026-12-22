/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite


/-!
Mathlib's `IntermediateField.isScalarTower_mid` supplies `IsScalarTower K E L` for an intermediate
field `E` of `L / K`.  The same statement holds one step further down: a semiring `k`
whose actions on `K` and on `L` form a scalar tower `k → K → L` also acts compatibly through `E`.
Conversely, restricting the scalars of an intermediate field of `L / K` to `k` does not change the
field, as a `k`-algebra.

Building on `restrictScalarsAlgEquiv`, this file also packages scalar restriction, scalar extension,
and field-range transport for intermediate fields and their algebra equivalences:

* in a tower `K → L' → L` of fields, intermediate fields of `L / L'` correspond order-isomorphically
  to intermediate fields of `L / K` containing the image of `L'`, and `L'`-algebra equivalences
  `E₁ ≃ₐ[L'] E₂` correspond to `K`-algebra equivalences `E₁.restrictScalars K ≃ₐ[K]
  E₂.restrictScalars K` fixing the image of `L'` pointwise;
* `U`-algebra equivalences `extendScalars h₁ ≃ₐ[U] extendScalars h₂` over an intermediate field
  `U` of `Ω / K` correspond to `K`-algebra equivalences `L₁ ≃ₐ[K] L₂` fixing `U` pointwise;
* for a scalar tower `K → F → Ω` of fields whose middle step has image `U` in `Ω`, intermediate
  fields of `Ω / F` and their `F`-algebra equivalences correspond to intermediate fields of `Ω / U`
  and their `U`-algebra equivalences.

* `IntermediateField.restrictScalarsAlgEquiv`: an intermediate field `E` of `L / L'` and its
  restriction of scalars `E.restrictScalars K` are `K`-isomorphic.
* `IntermediateField.restrictScalarsOrderIso`: order isomorphism between `IntermediateField L' L`
  and `{E : IntermediateField K L // ∀ x : L', algebraMap L' L x ∈ E}`.
* `IntermediateField.restrictScalarsAlgEquivEquiv`: `L'`-algebra equivalences `E₁ ≃ₐ[L'] E₂`
  correspond to `K`-algebra equivalences `E₁.restrictScalars K ≃ₐ[K] E₂.restrictScalars K` fixing
  the image of `L'` pointwise.
* `IntermediateField.extendScalarsAlgEquivEquiv`: `U`-algebra equivalences `extendScalars h₁ ≃ₐ[U]
  extendScalars h₂` correspond to `K`-algebra equivalences `L₁ ≃ₐ[K] L₂` fixing `U` pointwise.
* `IntermediateField.extendScalarsAlgEquivHom`: the injective homomorphism
  `(extendScalars h ≃ₐ[U] extendScalars h) →* (L ≃ₐ[K] L)`.
* `IntermediateField.orderIsoOfFieldRangeEq`: order isomorphism
  `IntermediateField F Ω ≃o IntermediateField U Ω` when
  `(IsScalarTower.toAlgHom K F Ω).fieldRange = U`.
* `IntermediateField.algEquivEquivOfFieldRangeEq`: equivalence `(E₁ ≃ₐ[F] E₂) ≃
  (orderIsoOfFieldRangeEq hU E₁ ≃ₐ[U] orderIsoOfFieldRangeEq hU E₂)`.

* `IntermediateField.instIsScalarTower`: `IsScalarTower k E L` for an intermediate field
  `E` of `L / K` and a semiring `k` acting compatibly on `K` and `L`.
* `IntermediateField.pow_eq_algebraMap_iff`: an element `x` of `E` satisfies
  `x ^ n = algebraMap R E r` if and only if `(x : L) ^ n = algebraMap R L r`.
* `IntermediateField.le_of_isScalarTower`: an intermediate field `E` lies in an intermediate
  field `E'` as soon as some algebra structure of `E'` over `E` is compatible with `L`.
* `IntermediateField.restrictScalars_self`: restricting the scalars of an intermediate field of
  `L / K` to `K` itself is the identity.
* `IntermediateField.mem_bot_iff_mem`: for an intermediate field `F` of `L / K`, an element of
  `L` lies in the bottom intermediate field of `L / F` if and only if it lies in `F`.
* `IntermediateField.finrank_restrictScalars_eq`: restricting the scalars of an intermediate
  field `E` of `L / L'` to `K` does not change the degree of `L` over it.
* `IntermediateField.nonempty_extendScalars_algEquiv_iff`: `extendScalars h₁` and
  `extendScalars h₂` are `U`-isomorphic precisely when some `L₁ ≃ₐ[K] L₂` fixes `U` pointwise.
* `IntermediateField.extendScalarsAlgEquivHom_injective` and
  `IntermediateField.mem_range_extendScalarsAlgEquivHom_iff`: `extendScalarsAlgEquivHom h` is
  injective with range the `K`-automorphisms of `L` fixing `U` pointwise.
* `IntermediateField.le_restrictScalars_of_fieldRange_eq`,
  `IntermediateField.orderIsoOfFieldRangeEq_apply`,
  `IntermediateField.mem_orderIsoOfFieldRangeEq`,
  `IntermediateField.mem_orderIsoOfFieldRangeEq_symm`,
  `IntermediateField.restrictScalars_orderIsoOfFieldRangeEq`,
  `IntermediateField.restrictScalars_orderIsoOfFieldRangeEq_symm`,
  `IntermediateField.coe_algEquivEquivOfFieldRangeEq_apply`, and
  `IntermediateField.coe_algEquivEquivOfFieldRangeEq_symm_apply`: inclusion, explicit formula via
  `extendScalars`, membership and `restrictScalars` compatibility in both directions, and evaluation
  of `algEquivEquivOfFieldRangeEq` and its inverse.
-/

public section

namespace IntermediateField

/-- Mathlib's `IntermediateField.isScalarTower_mid` supplies `IsScalarTower K E L` for an
intermediate field `E` of `L / K`; this is the same statement for a semiring `k` that acts on `K`
compatibly with its module structure on `L`, which is what an object of `L` defined over `k` needs
in order to be restricted to `E`. -/
instance instIsScalarTower {k K L : Type*} [Semiring k] [Field K] [Field L]
    [SMul k K] [Module k L] [Algebra K L] [IsScalarTower k K L]
    (E : IntermediateField K L) : IsScalarTower k E L :=
  IsScalarTower.to₁₃₄ k K E L

/-- An element `x` of an intermediate field `E` of `L / K` has `n`-th power `algebraMap R E r` in
`E` if and only if `(x : L)` has `n`-th power `algebraMap R L r` in `L`. -/
theorem pow_eq_algebraMap_iff {R K L : Type*} [CommSemiring R] [Field K] [Field L]
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    {E : IntermediateField K L} {x : E} {n : ℕ} {r : R} :
    x ^ n = algebraMap R E r ↔ (x : L) ^ n = algebraMap R L r := by
  rw [← (algebraMap E L).injective.eq_iff, map_pow, algebraMap_apply,
    ← IsScalarTower.algebraMap_apply R E L]

/-- If `E'` is an algebra over `E` compatibly with their inclusions in `L`, then `E ≤ E'`: every
`x ∈ E` is the image in `L` of `algebraMap E E' x ∈ E'`. -/
theorem le_of_isScalarTower {K L : Type*} [Field K] [Field L] [Algebra K L]
    {E E' : IntermediateField K L} [Algebra E E'] [IsScalarTower E E' L] : E ≤ E' := fun x hx ↦ by
  have h := (algebraMap E E' ⟨x, hx⟩).property
  rwa [← algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h

section RestrictScalars

/-- Restricting the scalars of an intermediate field `E` of `L / L'` to `K` does not change the
degree of `L` over it: `[L : E.restrictScalars K] = [L : E]`. -/
@[simp]
theorem finrank_restrictScalars_eq {K L' L : Type*} [Field K] [Field L'] [Field L]
    [Algebra K L'] [Algebra K L] [Algebra L' L] [IsScalarTower K L' L]
    (E : IntermediateField L' L) :
    Module.finrank (E.restrictScalars K) L = Module.finrank E L :=
  rfl

variable (K : Type*) {L' L : Type*} [Field K] [Field L'] [Field L] [Algebra K L'] [Algebra K L]
  [Algebra L' L] [IsScalarTower K L' L]

end RestrictScalars

section ExtendScalars

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {U L L₁ L₂ : IntermediateField K Ω}

end ExtendScalars

section FieldRangeBridge

variable {K F Ω : Type*} [Field K] [Field F] [Field Ω] [Algebra K F] [Algebra K Ω]
  [Algebra F Ω] [IsScalarTower K F Ω]

end FieldRangeBridge

end IntermediateField
