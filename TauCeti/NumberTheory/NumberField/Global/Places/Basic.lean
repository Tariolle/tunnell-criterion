/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Order.Filter.Cofinite
import Mathlib.NumberTheory.NumberField.Units.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.Normed.Field.WithAbs
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.RingTheory.DedekindDomain.Factorization
public import Backport.Patch.Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
Mathlib indexes the two kinds of place of a number field `K` by two unrelated types: the finite
places by `IsDedekindDomain.HeightOneSpectrum (𝓞 K)` and the infinite places by
`NumberField.InfinitePlace K`.  Both carry an absolute value, but with different normalizations,
and the product formula `NumberField.prod_abs_eq_one` is stated as a product over the finite
places times a product over the infinite places.

This file introduces the single indexing type `TauCeti.GlobalNumberFields.Place K` for all places
of `K`, together with the normalized absolute value `‖·‖_v` attached to a place `v`, and states
the product formula as one `finprod` over that type.

The normalization is the one that makes the product formula hold with all exponents equal to one:

* at a finite place `v`, `‖x‖_v` is the `v`-adic absolute value `NumberField.HeightOneSpectrum.
  adicAbv`, that is `(N v) ^ (-v x)`;
* at a real place `w`, `‖x‖_w = |x|` computed through the real embedding;
* at a complex place `w`, `‖x‖_w = |x| ^ 2` computed through either complex embedding.

Because of the square at the complex places, `‖·‖_v` is not an `AbsoluteValue` — it does not
satisfy the triangle inequality there — so it is bundled as a `MonoidWithZeroHom`.  This is the
standard normalization: `‖·‖_v` is the module of the local field at `v`, which is what the idele
norm and the product formula require.

Heights in Diophantine approximation instead use the degree-normalized absolute value
`TauCeti.GlobalNumberFields.normAbs`, written `|·|_v`, the `[K : ℚ]`-th root of `‖·‖_v`, whose
products over the places give absolute heights.

* `TauCeti.GlobalNumberFields.Place`: the places of `K`, finite and infinite together.
* `TauCeti.GlobalNumberFields.normalizedAbsValue`: the normalized absolute value at a place.
* `TauCeti.GlobalNumberFields.normAbs`: its `[K : ℚ]`-th root, the degree-normalized absolute value.

* `TauCeti.GlobalNumberFields.forall_normalizedAbsValue_inl_le_one_iff`: an element of `K` is an
  algebraic integer exactly when its normalized absolute value is at most `1` at every finite
  place.
* `TauCeti.GlobalNumberFields.hasFiniteMulSupport_normalizedAbsValue`: a nonzero element of `K`
  has normalized absolute value `1` at all but finitely many places.
* `TauCeti.GlobalNumberFields.finprod_normalizedAbsValue_eq_one`: the product formula, as a single
  product over all places of `K`; `TauCeti.GlobalNumberFields.finprod_normAbs_eq_one` is its
  degree-normalized form.
* `TauCeti.GlobalNumberFields.hasFiniteMulSupport_iSup_normalizedAbsValue`: a nonzero tuple has
  largest normalized absolute value `1` at all but finitely many places.
* `TauCeti.GlobalNumberFields.one_lt_prod_infinitePlace_pow_mult`: a nonzero algebraic integer
  that is not a unit has `∏ u, u π ^ mult u > 1` over the infinite places `u`.

* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II.
* J. Neukirch, *Algebraic Number Theory*, Chapter III.
* J.-H. Evertse and R. G. Ferretti, *A further improvement of the quantitative Subspace
  Theorem*, Ann. of Math. 177 (2013), §1.1 (for `normAbs`).
-/

public section

open Function IsDedekindDomain NumberField
open scoped NNReal NumberField

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-- A place of a number field `K`: either a finite place, indexed by a height one prime of `𝓞 K`,
or an infinite place.  This is an abbreviation for the disjoint union of Mathlib's two indexing
types; it is the uniform vocabulary in which statements ranging over *all* places of `K` (the
product formula, the restricted product defining the adeles, the idele norm) are phrased. -/
abbrev Place : Type _ := HeightOneSpectrum (𝓞 K) ⊕ InfinitePlace K

variable {K}

/-- The normalized absolute value at a place of a number field: the `v`-adic absolute value at a
finite place `v`, and `w x ^ w.mult` at an infinite place `w`, so that a real place contributes
`|x|` and a complex place contributes `|x| ^ 2`.

At a complex place this is not subadditive, so it is bundled as a `MonoidWithZeroHom` rather than
as an `AbsoluteValue`. -/
noncomputable def normalizedAbsValue : Place K → K →*₀ ℝ
  | .inl v => (NumberField.HeightOneSpectrum.adicAbv K v).toMonoidWithZeroHom
  | .inr w =>
    { toFun x := w x ^ w.mult
      map_zero' := by simp [zero_pow InfinitePlace.mult_ne_zero]
      map_one' := by simp
      map_mul' x y := by simp [mul_pow] }

@[simp]
theorem normalizedAbsValue_inl (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    normalizedAbsValue (Sum.inl v) x = NumberField.HeightOneSpectrum.adicAbv K v x := (rfl)

@[simp]
theorem normalizedAbsValue_inr (w : InfinitePlace K) (x : K) :
    normalizedAbsValue (Sum.inr w) x = w x ^ w.mult := (rfl)

section Integers

variable (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K)

/-- An algebraic integer has normalized absolute value exactly `1` at a finite place precisely
when it avoids the corresponding prime. -/
theorem normalizedAbsValue_inl_algebraMap_eq_one_iff :
    normalizedAbsValue (Sum.inl v) (algebraMap (𝓞 K) K x) = 1 ↔ x ∉ v.asIdeal := by
  rw [normalizedAbsValue_inl, ← FinitePlace.norm_embedding]
  exact FinitePlace.norm_eq_one_iff_notMem K v x

end Integers

variable {x : K}

/-- The finite part of the product formula, indexed by the height one primes of `𝓞 K`. -/
theorem finprod_normalizedAbsValue_inl (hx : x ≠ 0) :
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), normalizedAbsValue (Sum.inl v) x =
      |(Algebra.norm ℚ) x|⁻¹ := by
  have h (v : HeightOneSpectrum (𝓞 K)) : normalizedAbsValue (Sum.inl v) x =
      (FinitePlace.equivHeightOneSpectrum.symm v) x := by
    rw [normalizedAbsValue_inl, FinitePlace.equivHeightOneSpectrum_symm_apply,
      FinitePlace.norm_embedding]
  rw [finprod_congr h,
    finprod_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm
      (f := fun w : FinitePlace K ↦ w x),
    FinitePlace.prod_eq_inv_abs_norm hx]

/-! ### The degree-normalized absolute value -/

end TauCeti.GlobalNumberFields
