/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.NormForm
public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Algebra.Ring.Semireal.Defs
public import Mathlib.Algebra.Central.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Algebra.BrauerGroup.Defs
public import Mathlib.Algebra.Central.Matrix
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.MatrixAlgebra
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Unique
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.LittleWedderburn
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import TauCeti.FieldTheory.IsSepClosed
public import Mathlib.Algebra.Central.End
public import Mathlib.Algebra.Azumaya.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Algebra.TensorProduct.BaseChange
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Central.Defs
public import TauCeti.Algebra.Quaternion.SplittingCriterion
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import TauCeti.FieldTheory.SquareClassGroup.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.NeZero
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Fin.SuccPredOrder
public import Mathlib.Order.SuccPred.IntervalSucc
public import TauCeti.LinearAlgebra.QuadraticForm.Binary
public import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Cancellation
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Discriminant
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.TensorProduct
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Decomposition
public import TauCeti.Algebra.Quaternion.AlgEquiv
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic


/-!
Over a field `K` in which two is invertible, two regular quadratic forms of the same rank `n ≤ 3`
are isometric exactly when they have the same discriminant `d` and the same Hasse invariant `s`
(Lam V.3.21). The bound on the rank cannot be dropped: over `ℝ` the forms `⟨1, 1, 1, 1⟩` and
`⟨-1, -1, -1, -1⟩` both have trivial discriminant and trivial Hasse invariant, since
`[(-1, -1)]⁶ = 1`, and they are not isometric, one being positive and the other negative definite.

The class-level theorem is stated for `RegularFormClass K`; its form-level counterpart applies to
regular forms on finite-dimensional spaces of the same dimension. Use either theorem after proving
equality of the rank, discriminant, and Hasse invariant, together with the bound `n ≤ 3`.

The file also records isotropy in rank two: a regular binary form is isotropic exactly when its
discriminant is the class of `-1`, that is, exactly when it is a hyperbolic plane. Through the
isotropy of `⟨-c⟩ ⊥ q`, this describes the units represented by a form `q` of rank one: they are
the units in its discriminant square class.

* `TauCeti.RegularFormClass.hasseInvariant_mk_neg_neg_mul`: the Hasse invariant of
  `⟨-a, -b, ab⟩` is `[(a, b)] · [(-1, -1)]`.
* `TauCeti.RegularFormClass.exists_eq_mk_neg_neg_mul`: a class of rank three and trivial
  discriminant is the class of some `⟨-a, -b, ab⟩`.
* `TauCeti.RegularFormClass.eq_iff_discr_eq_and_hasseInvariant_eq`: classes of the same rank at
  most three are equal exactly when their discriminants and Hasse invariants agree.
* `QuadraticForm.equivalent_iff_discr_eq_and_hasseInvariant_eq`: the same statement for regular
  forms on finite-dimensional spaces of the same dimension at most three.
* `TauCeti.RegularFormClass.not_anisotropic_iff_discr_eq_neg_one_of_rank_eq_two`,
  `QuadraticForm.not_anisotropic_iff_discr_eq_neg_one_of_finrank_eq_two`: a regular binary form
  is isotropic exactly when its discriminant is the class of `-1`.
* `QuadraticForm.mem_unitValueSet_iff_squareClass_eq_discr_of_finrank_eq_one`: a regular form of
  dimension one represents exactly the units in its discriminant square class.

* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67,
  American Mathematical Society (2005), Chapter V, §3, (3.21).
-/

public section

open Finset QuadraticMap

namespace TauCeti

universe u

variable {K : Type u} [Field K] [Invertible (2 : K)]

namespace RegularFormClass


/-! ### Isotropy in rank two -/

/-- **Isotropy in rank two.** A regular-form class of rank two is isotropic exactly when its
discriminant is the class of `-1`, that is, exactly when it is the hyperbolic class. -/
theorem not_anisotropic_iff_discr_eq_neg_one_of_rank_eq_two {x : RegularFormClass K}
    (hx : x.rank = 2) : ¬x.Anisotropic ↔ discr x = squareClass (-1 : Kˣ) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [eq_hyperbolicClass_of_rank_eq_two_of_not_anisotropic hx h]
    exact discr_hyperbolicClass
  · rw [eq_hyperbolicClass_of_rank_eq_two_of_discr_eq_neg_one hx h]
    simpa using not_anisotropic_hyperbolicClass_add (0 : RegularFormClass K)

end RegularFormClass

end TauCeti

namespace QuadraticForm

open TauCeti

universe u

variable {K : Type u} [Field K] [Invertible (2 : K)]

/-- **Isotropy in dimension two.** A regular quadratic form on a space of dimension two is
isotropic exactly when its discriminant is the class of `-1`. -/
theorem not_anisotropic_iff_discr_eq_neg_one_of_finrank_eq_two {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (Q : _root_.QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hV : Module.finrank K V = 2) :
    ¬Q.Anisotropic ↔ RegularFormClass.discr (formClass Q hQ) = squareClass (-1 : Kˣ) := by
  rw [← anisotropic_formClass Q hQ]
  exact RegularFormClass.not_anisotropic_iff_discr_eq_neg_one_of_rank_eq_two
    (by rwa [rank_formClass])

end QuadraticForm
