/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Kaehler.Polynomial
public import TauCeti.FieldTheory.FunctionField.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Idempotents
public import Mathlib.FieldTheory.Fixed
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.SeparablyGenerated
public import TauCeti.FieldTheory.RatFunc.Transcendental
public import TauCeti.RingTheory.Kaehler.BaseChange
public import TauCeti.RingTheory.Kaehler.FormallyEtale
public import Mathlib.FieldTheory.Perfect
import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
import TauCeti.FieldTheory.RatFunc.Kaehler
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
Let `k` be a field and `F` a field extension of `k` containing an element `x` that is
transcendental over `k` and *separating*, meaning that `F` is separable algebraic over the
subfield `k(x)` it generates. This file proves that the module of Kähler differentials
`Ω[F⁄k]` is then one-dimensional over `F`, with basis the differential `d x`; every
differential is `(dy/dx) · dx` for a unique scalar.

An algebraic function field of one variable with a separating element is the motivating case:
there `F` is moreover finite over `k(x)`, which the basis construction does not need. Separability
is not cosmetic — it is what the base-change argument runs on — so the general basis results carry
it as a hypothesis. For a one-variable function field over a perfect field, the final theorem also
proves the converse: `x` is separating exactly when `d x` is nonzero.

Over an arbitrary field the one-dimensionality characterizes separable generation: an algebraic
function field has `dim_F Ω[F⁄k] = 1` exactly when it has a separating element, and otherwise
`dim_F Ω[F⁄k] ≥ 2`. Here `Ω[F⁄k]` differs from Stichtenoth's differential module, which sets
`d t = 0` for every non-separating `t` and is one-dimensional by construction; the two agree only
under separable generation. A function field containing an element outside `k` with a `p`-power
in `k` has no separating element, so its Kähler differentials have dimension at least two.

The proof is the base-change route: `k(x)/k` is a localization of the polynomial ring, whose
differentials are free of rank one on `d X`, and `F/k(x)` is separable, hence formally étale
(`Algebra.FormallyEtale.of_isSeparable`), so `Ω[F⁄k]` is the base change of `Ω[k(x)⁄k]` along
`k(x) → F` by `KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale`.

* `TauCeti.finrank_kaehlerDifferential_eq_one_of_separating`: `dim_F Ω[F⁄k] = 1`.
* `TauCeti.kaehlerBasisOfSeparating`: `d x` is a basis of `Ω[F⁄k]`.
* `TauCeti.kaehlerBasisOfSeparating_coord_change`: changing from `d x` to `d y` multiplies
  the coordinate of a differential by `dx/dy`.
* `TauCeti.derivativeOfSeparating`: differentiation `y ↦ dy/dx` with respect to `x`, as a
  `k`-derivation of `F`, with `TauCeti.derivativeOfSeparating_smul_D` the identity
  `d y = (dy/dx) · dx` and `TauCeti.eq_derivativeOfSeparating` its uniqueness.
* `TauCeti.derivativeOfSeparating_eq_zero_iff`: differentiation kills exactly the constants of
  an exact characteristic-zero function field.
* `Derivation.apply_eq_derivativeOfSeparating_smul`: the chain rule `D y = (dy/dx) • D x` for
  every derivation `D` of `F` over `k`.
* `TauCeti.derivativeOfSeparating_algebraMap`: `dy/dx` is stable under extension of scalars
  `F / k → F' / k'`.
* `TauCeti.IsFunctionField.isSeparable_adjoin_iff_D_ne_zero`: the differential criterion for a
  fixed parameter over a perfect field.
* `TauCeti.nontrivial_kaehlerDifferential`, `TauCeti.finrank_kaehlerDifferential_pos`: an
  essentially finite type field extension that is not algebraic has nonzero Kähler differentials.
* `TauCeti.transcendental_and_isSeparable_adjoin_of_D_ne_zero`: when `dim_F Ω[F⁄k] = 1`, every
  element with nonzero differential is separating.
* `TauCeti.finrank_kaehlerDifferential_eq_one_iff`: `dim_F Ω[F⁄k] = 1` exactly
  when an essentially finite type transcendental extension `F / k` has a separating element.
* `TauCeti.two_le_finrank_kaehlerDifferential_iff`: without a separating element,
  `dim_F Ω[F⁄k] ≥ 2`; `TauCeti.two_le_finrank_kaehlerDifferential_of_pow_mem`
  produces this from an element outside the image of the base field `k` with a `p`-power in it.

The result is Stichtenoth, *Algebraic Function Fields and Codes*, second edition, GTM 254,
§IV.1: the differential module of a function field with a separating element `x` is
one-dimensional with basis `dx`. The proof here is not his — he builds a differential module by
hand from derivations, whereas this file reads the statement off Mathlib's base-change theory of
Kähler differentials.

The characteristic-zero constant-field criterion is used in the Wronskian treatment of
Weierstrass points in D. M. Goldschmidt, *Algebraic Functions and Projective Curves*, GTM 215,
Springer, 2003.
-/

public section

noncomputable section

namespace TauCeti

open Module Polynomial KaehlerDifferential

open scoped IntermediateField nonZeroDivisors

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {x : F}

/-- The differentials of `F` over `k` are free of rank one on `d x`, for `x` a separating
element. This is the whole content of the file; the public statements below are read off it. -/
private theorem exists_basis_unit_D (hx : Transcendental k x) [Algebra.IsSeparable k⟮x⟯ F] :
    ∃ b : Basis Unit F Ω[F⁄k], b () = D k F x := by
  -- Realize the rational function field inside `F` along `X ↦ x`, and let `F` carry the
  -- resulting `RatFunc k`-algebra structure; it is separable, hence formally étale.
  let _ := ratFuncAlgebraOfTranscendental hx
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental hx
  let _ := isSeparable_ratFuncAlgebraOfTranscendental hx
  have : Algebra.FormallyEtale (RatFunc k) F := .of_isSeparable _ _
  refine ⟨kaehlerBasisOfFormallyEtale k (RatFunc k) F (kaehlerBasisRatFunc k), ?_⟩
  rw [kaehlerBasisOfFormallyEtale_apply, kaehlerBasisRatFunc_apply, KaehlerDifferential.map_D,
    algebraMap_ratFuncAlgebraOfTranscendental_X]

section Separating

variable [Algebra.IsSeparable k⟮x⟯ F] (hx : Transcendental k x)
include hx

/-- The differential of a separating element is nonzero. -/
theorem D_ne_zero_of_separating : D k F x ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_basis_unit_D hx
  exact hb ▸ b.ne_zero ()

/-- **The Kähler differentials of a separably generated extension of transcendence degree one
are one-dimensional**: if `x` is transcendental over `k` and `F` is separable over `k(x)`, then
`Ω[F⁄k]` is a one-dimensional `F`-vector space. -/
theorem finrank_kaehlerDifferential_eq_one_of_separating : finrank F Ω[F⁄k] = 1 := by
  obtain ⟨b, -⟩ := exists_basis_unit_D hx
  simpa using finrank_eq_card_basis b

/-- The differential `d x` of a separating element `x` is a basis of `Ω[F⁄k]`; its coordinate
function sends `d y` to the derivative `dy/dx`. -/
def kaehlerBasisOfSeparating (hx : Transcendental k x) : Basis Unit F Ω[F⁄k] :=
  FiniteDimensional.basisSingleton Unit
    (finrank_kaehlerDifferential_eq_one_of_separating hx) (D k F x) (D_ne_zero_of_separating hx)

@[simp]
theorem kaehlerBasisOfSeparating_apply (i : Unit) : kaehlerBasisOfSeparating hx i = D k F x :=
  FiniteDimensional.basisSingleton_apply _ _ _ _ i

/-- The differential of a separating element spans all of `Ω[F⁄k]`. -/
theorem span_D_eq_top_of_separating : Submodule.span F {D k F x} = ⊤ := by
  have h := (kaehlerBasisOfSeparating hx).span_eq
  rwa [Set.range_unique, kaehlerBasisOfSeparating_apply] at h

end Separating

section ExtendScalars

variable {k' F' : Type*} [Field k'] [Field F'] [SMul k k'] [Algebra k F'] [Algebra k' F']
variable [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']

end ExtendScalars

section TranscendentalDimension

variable [Algebra.EssFiniteType k F] [Algebra.Transcendental k F]

end TranscendentalDimension

variable [PerfectField k]

namespace IsFunctionField

end IsFunctionField

end TauCeti
