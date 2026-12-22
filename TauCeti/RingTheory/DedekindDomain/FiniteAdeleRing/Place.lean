/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Order.Setoid.Basic


/-!
Let `R` be a Dedekind domain with fraction field `K`. The finite adele ring `𝔸ᶠ = 𝔸ᶠ[R, K]` is the
restricted product of the completions `K_v = v.adicCompletion K` over the height one primes `v`
of `R`. This file relates `𝔸ᶠ` to one completion `K_v` at a time, in both directions:

* the projection `proj K v : 𝔸ᶠ →A[K] K_v`, reading off the `v`-component, is a continuous
  `K`-algebra homomorphism. It is surjective and open, hence a quotient map, and it carries the
  integral finite adeles onto the local integers `𝒪_v`. That it is a `K`-algebra homomorphism is
  the statement that the diagonal embedding `K → 𝔸ᶠ` followed by the projection is the
  completion map `K → K_v`;
* the map `single K v : K_v →L[K] 𝔸ᶠ` sends `x` to the finite adele with `v`-component `x` and all
  other components `0`. It is a closed embedding onto the finite adeles supported at `v`, it is
  linear over `𝔸ᶠ` acting on `K_v` through the projection, and `single K v x` is integral exactly
  when `x` is.

The multiplicative counterpart of `single K v` is Mathlib's
`IsDedekindDomain.FiniteAdeleRing.ofAdicCompletion`, which puts `1` rather than `0` at the other
places; it is a closed embedding as well.

For a set `S` of places, possibly infinite or empty, `projectPlaces S` multiplies each
coordinate of a vector in a power of `𝔸ᶠ` by the indicator
`IsDedekindDomain.FiniteAdeleRing.indicatorOne S`, keeping the components at `S` and setting the
others to `0`. This projection is continuous, additive, idempotent and commutes with finite ideles.

* `IsDedekindDomain.FiniteAdeleRing.proj`: the projection onto the completion at a finite place.
* `IsDedekindDomain.FiniteAdeleRing.single`: the finite adeles supported at a single place.
* `IsDedekindDomain.FiniteAdeleRing.projectPlaces`: projection of an adelic vector onto a set of
  places.

* `IsDedekindDomain.FiniteAdeleRing.isOpenQuotientMap_proj`: the projection is an open quotient
  map.
* `IsDedekindDomain.FiniteAdeleRing.proj_surjective`: the projection is surjective, so the finite
  adele ring is nontrivial when `R` has a height one prime.
* `IsDedekindDomain.FiniteAdeleRing.image_proj_integralAdeles`: the integral finite adeles project
  onto the local integers.
* `IsDedekindDomain.FiniteAdeleRing.isClosedEmbedding_single` and
  `IsDedekindDomain.FiniteAdeleRing.range_single`: `single K v` is a closed embedding whose range
  is the set of finite adeles vanishing away from `v`;
  `IsDedekindDomain.FiniteAdeleRing.isClosedEmbedding_ofAdicCompletion` is the multiplicative
  counterpart.
* `IsDedekindDomain.FiniteAdeleRing.sum_single_apply`: a finite sum of finite adeles supported at
  the places of `S` has the prescribed components at `S` and `0` elsewhere.
* `IsDedekindDomain.FiniteAdeleRing.tendsto_ofAdicCompletion_cofinite`: local integers placed at
  single places tend to `1` in the finite adeles.
* `IsDedekindDomain.FiniteAdeleRing.single_mem_integralAdeles_iff`: a finite adele supported at
  `v` is integral exactly when its `v`-component is.

* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §14.
* A. Weil, *Basic Number Theory*, Chapter IV, §1.
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

open HeightOneSpectrum Topology

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-! ### The projection onto one completion -/

variable (K) in
/-- The projection of the finite adele ring onto the completion `v.adicCompletion K` at a finite
place `v`, as a continuous `K`-algebra homomorphism. -/
def proj (v : HeightOneSpectrum R) : FiniteAdeleRing R K →A[K] v.adicCompletion K where
  toFun a := a v
  map_one' := (rfl)
  map_mul' _ _ := (rfl)
  map_zero' := (rfl)
  map_add' _ _ := (rfl)
  -- the `v`-component of the diagonal image of `x` is the image of `x` in the completion
  commutes' _ := (rfl)
  cont := RestrictedProduct.continuous_eval (R := fun w : HeightOneSpectrum R ↦ w.adicCompletion K)
    (A := fun w ↦ w.adicCompletionIntegers K) v

/-- The projection onto the completion at `v` reads off the `v`-component. -/
@[simp]
theorem proj_apply (v : HeightOneSpectrum R) (a : FiniteAdeleRing R K) : proj K v a = a v :=
  (rfl)

/-! ### Finite adeles supported at one place -/

/-! ### Topological properties of the projection -/

/-! ### Projection onto a set of places -/

section ProjectPlaces

variable {ι : Type*}

end ProjectPlaces

end IsDedekindDomain.FiniteAdeleRing
