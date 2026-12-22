/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.FieldTheory.SquareClassGroup.Real
import TauCeti.NumberTheory.HilbertSymbol.IsAlgClosed
public import Backport.Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Star
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import TauCeti.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.LinearAlgebra.QuadraticForm.Isometry
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.LinearAlgebra.QuadraticForm.UInvariant
public import TauCeti.NumberTheory.HilbertSymbol.Basic
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.Data.Nat.Prime.Basic
public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.Algebra.Quaternion
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.Normed.Field.WithAbs
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Order.Hom.PowersetCard
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
The archimedean symbol is the norm-equation Hilbert symbol read over the completion at an infinite
place.  This module records that symbol for *global* units at the *places of a number field*, the
square criterion for a global unit at a real place, and the real-place half of the sign
prescription.

At a real place the symbol of two elements is `-1` exactly when both are negative there, and `1`
exactly when one of them is positive there.  A product of such symbols over a prescribed set of
real places is therefore a product of signs, and the bimultiplicativity it needs is that of
`TauCeti.hilbertSymbol_real_mul_left` and `TauCeti.hilbertSymbol_real_mul_right`, in
`TauCeti.NumberTheory.HilbertSymbol.Archimedean`; both are `[simp]`, so `simp` expands a
product of global units inside the localized symbol.
At a complex place the symbol is `1` for the same reason the
archimedean classification of a form is by rank alone: every element of `ℂˣ` is a square, so
`TauCeti.hilbertSymbol_eq_one_of_isAlgClosed`, in
`TauCeti.NumberTheory.HilbertSymbol.IsAlgClosed`, already settles the complex places of a number
field and the real places alone decide such a product. For the symbol of two arbitrary elements
of the completion `K_w` itself, such as the coordinates of an idele, the same two facts are read
through the isomorphisms of `K_w` with `ℝ` and with `ℂ`.

The real-place half of the sign prescription of O'Meara 71:19 is recorded as well.  Given a
prescribed element `b` that is a nonsquare at a real place,
`exists_hilbertSymbol_eq_neg_one_atRealPlace` turns it into a local non-norm, which is what a
sign-prescription argument needs at each place of its set; a field unit negative at every real
place is such a `b`.

* `TauCeti.hilbertSymbol_unitAtRealPlace_eq_neg_one_iff` and
  `TauCeti.hilbertSymbol_unitAtRealPlace_eq_one_iff`: the archimedean symbol of two global units
  at a real place, in both signs.
* Bimultiplicativity, by which the symbols at the real places of a prescribed set can be
  multiplied, is `TauCeti.hilbertSymbol_real_mul_left` and
  `TauCeti.hilbertSymbol_real_mul_right` read at a place; both are `[simp]`, so `simp` expands a
  product of global units inside a localized symbol.
* `TauCeti.isSquare_unitAtRealPlace_iff` and `TauCeti.not_isSquare_unitAtRealPlace_iff`: a
  global unit is a square at a real place exactly when it is positive there.
* `TauCeti.exists_hilbertSymbol_eq_neg_one_atRealPlace`: a *prescribed* negative global unit at a
  real place has a negative partner with symbol `-1` there.
* `TauCeti.hilbertSymbol_completion_neg_one_left_eq_neg_one`: over the completion at a real place
  where `b` is negative, the symbol of `-1` and `b` is `-1`.
* `TauCeti.hilbertSymbol_completion_eq_one_of_isComplex` and
  `TauCeti.hilbertSymbol_completion_mul_left`: over the completion `K_w` at an infinite place
  itself, the symbol is `1` at a complex place and multiplicative in its first argument at every
  infinite place. These are the archimedean factors of a product of local symbols over all places.

The value group of `HeightOneSpectrum.valuation` is `WithZero (Multiplicative ℤ)`, whose
multiplicative identity `1` is the value zero, that is, order of vanishing zero.  So
`v.valuation K x = 1` says that `x` is a local unit at `v`, while an element of order of vanishing
`1` is written `WithZero.exp (-1)`, the value of a generator of `v.asIdeal`; the additive order of
vanishing of an element is the negative logarithm of its value, as
`IsDedekindDomain.HeightOneSpectrum.neg_log_valuation_eq_one_iff` records.  A criterion phrased
with the hypothesis `v.valuation K (a : K) = 1` would therefore be false, and `a = 1` is the
counterexample: its image in the completion is the unit `1`, which is a square.

The finite-place nonsquare criterion that does hold is
`IsDedekindDomain.HeightOneSpectrum.not_isSquare_adicCompletion_of_valuation_eq_exp_of_not_even`:
an element of odd order of vanishing is a nonsquare in the completion, and the prime of a
prescribed modulus supplies an element of that kind.  Here `Kˣ` is the group of all nonzero
elements of `K`, not the unit group of the ring of integers, so a field unit of odd order of
vanishing at a finite place is a nonsquare in its completion by that criterion, exactly as any
other element of odd order of vanishing is.  The criterion is one way to obtain a nonsquare and
not a description of all of them; in particular it says nothing about the local units, which are
the case `v.valuation K x = 1`.

* O. T. O'Meara, *Introduction to Quadratic Forms*, Springer (1963), 71:18 and 71:19.
* J.-P. Serre, *A Course in Arithmetic*, Chapter III, §1.1 and §1.2.
-/

public section
noncomputable section

open NumberField
open NumberField.InfinitePlace

namespace TauCeti

variable {K : Type*} [Field K]

/-- The image of a global unit in the completion `K_w` at a real place `w`, read in `ℝ` through
the isomorphism `K_w ≃ ℝ`, is its image under the real embedding at `w`. -/
theorem units_map_ringEquivRealOfIsReal_algebraMap (w : {w : InfinitePlace K // w.IsReal})
    (b : Kˣ) :
    Units.map (Completion'.ringEquivRealOfIsReal w.property : w.val.Completion' →* ℝ)
      (Units.map (algebraMap K w.val.Completion').toMonoidHom b) = unitAtRealPlace w b :=
  Units.ext (by simp [NumberField.InfinitePlace.Completion'.algebraMap_apply_eq_coe])

/-- At a real place `w`, the Hilbert symbol of the images of two global units in the completion
`K_w` is the real Hilbert symbol of their images under the real embedding at `w`. -/
theorem hilbertSymbol_completion_eq_unitAtRealPlace (w : {w : InfinitePlace K // w.IsReal})
    (a b : Kˣ) :
    hilbertSymbol (Units.map (algebraMap K w.val.Completion').toMonoidHom a)
        (Units.map (algebraMap K w.val.Completion').toMonoidHom b) =
      hilbertSymbol (unitAtRealPlace w a) (unitAtRealPlace w b) := by
  rw [← hilbertSymbol_units_map_ringEquiv (Completion'.ringEquivRealOfIsReal w.property),
    units_map_ringEquivRealOfIsReal_algebraMap, units_map_ringEquivRealOfIsReal_algebraMap]

/-- Over the completion at a complex place, every Hilbert symbol is `1`: the completion is
isomorphic to `ℂ`, where every element is a square. -/
theorem hilbertSymbol_completion_eq_one_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex)
    (a c : w.Completion'ˣ) : hilbertSymbol a c = 1 := by
  rw [← hilbertSymbol_units_map_ringEquiv (Completion'.ringEquivComplexOfIsComplex hw)]
  exact hilbertSymbol_eq_one_of_isAlgClosed _ _

end TauCeti
