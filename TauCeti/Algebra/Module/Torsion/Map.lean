/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations


/-!
Let `r` be an element of a commutative semiring `R`. A linear map `f : M → N` carries the
`r`-torsion `M[r] = Submodule.torsionBy R M r` into `N[r]`; its restriction
`TauCeti.torsionByMap r f : M[r] →ₗ[R] N[r]` is the action on morphisms of the functor
`M ↦ M[r]`, dual to Mathlib's `QuotSMulTop.map` for `M ↦ M ⧸ rM`. This functor is left exact.

Along an exact sequence `M₁ → M₂ → M₃` the map `M₂[r] → M₃[r]` is injective when `M₁ → M₂` is
injective and multiplication by `r` is injective on `M₁`, and it is surjective when `M₂ → M₃` is
surjective and multiplication by `r` is surjective on `M₁`. Hence a surjection with uniquely
`r`-divisible kernel induces a bijection on `r`-torsion, so every `r`-torsion point lifts uniquely.

The connecting map `M₃[r] → M₁ ⧸ rM₁` of a short exact sequence, and the six-term exact sequence
it completes, are in `TauCeti.Algebra.Module.Torsion.Snake`.

For any ideal `I`, an `R`-linear map also induces an `R ⧸ I`-linear map on the submodules
annihilated by `I`. For a maximal ideal this gives maps on socles over the residue field.

* `TauCeti.torsionByMap`: the restriction `M[r] →ₗ[R] N[r]` of a linear map.
* `TauCeti.torsionByLinearMap`: `TauCeti.torsionByMap` promoted to an `R ⧸ (r)`-linear map.
* `LinearMap.torsionByIdeal`: the induced `R ⧸ I`-linear map on `I`-torsion.

* `TauCeti.injective_torsionByMap`, `TauCeti.exact_torsionByMap`: `M[r]` is left exact.
* `TauCeti.injective_torsionByMap_of_injective_smul`: along an exact sequence `0 → M₁ → M₂ → M₃`,
  the map `M₂[r] → M₃[r]` is injective when multiplication by `r` is injective on `M₁`.
* `TauCeti.surjective_torsionByMap_of_surjective_smul`: along an exact sequence
  `M₁ → M₂ → M₃ → 0`, the map `M₂[r] → M₃[r]` is surjective when multiplication by `r` is
  surjective on `M₁`.
* `TauCeti.bijective_torsionByMap_of_bijective_ker_smul`,
  `TauCeti.existsUnique_torsion_lift_of_bijective_ker_smul`: a surjection with uniquely
  `r`-divisible kernel induces a bijection on `r`-torsion and lifts `r`-torsion uniquely.
-/

public section

open Function Submodule

namespace TauCeti

section Map

variable {R : Type*} [CommSemiring R] (r : R) {M N P : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- A linear map carries `r`-torsion to `r`-torsion; this is its restriction `M[r] →ₗ[R] N[r]`,
the action on morphisms of the functor `M ↦ M[r]` dual to `QuotSMulTop.map`. -/
def torsionByMap (f : M →ₗ[R] N) : torsionBy R M r →ₗ[R] torsionBy R N r :=
  f.restrict fun x hx ↦ by
    rw [mem_torsionBy_iff] at hx ⊢
    rw [← map_smul, hx, map_zero]

@[simp]
theorem coe_torsionByMap_apply (f : M →ₗ[R] N) (x : torsionBy R M r) :
    (torsionByMap r f x : N) = f x :=
  (rfl)

variable {r}

/-- The restriction of an injective linear map to the `r`-torsion is injective. -/
theorem injective_torsionByMap {f : M →ₗ[R] N} (hf : Injective f) :
    Injective (torsionByMap r f) := fun _ _ h ↦
  Subtype.ext <| hf <| congrArg Subtype.val h

end Map

section Exact

variable {R : Type*} [CommSemiring R] {r : R} {M₁ M₂ M₃ : Type*} [AddCommMonoid M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommMonoid M₃] [Module R M₃] {f : M₁ →ₗ[R] M₂}
  {g : M₂ →ₗ[R] M₃}

end Exact

end TauCeti

section QuotientLinear

namespace TauCeti

variable {R : Type*} [CommRing R] (r : R) {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]

end TauCeti

namespace LinearMap

variable {A M N P : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]

end LinearMap

end QuotientLinear

namespace TauCeti

section Lift

variable {R : Type*} [CommSemiring R] (r : R) {M N : Type*}
  [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]

end Lift

end TauCeti
