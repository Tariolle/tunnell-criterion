/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.Normal.Closure
public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Reduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.TautologicalPoint
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Determinant
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
Let `W` be an elliptic curve over a finite field `F` with `q` elements, and `K` an extension of
`F`. The base-changed `q`-power Frobenius `π` of `W⁄K` (`TauCeti.Isogeny.baseChangeFrobenius`)
acts on the points of `W` over `K` as the `q`-power map on coordinates. When `K` is algebraic over
`F`, that map is the Frobenius automorphism `σ` of `K` over `F`, so on `N`-torsion `π` acts as the
Galois automorphism `σ`.

When `K` is separably closed and `N` is invertible in `K`, the determinant of the action of `π` on
`E[N]` is `q = deg π` modulo `N` (Silverman III.8.6): base change preserves the degree, so this is a
case of `TauCeti.Isogeny.Hom.det_torsionLinearMap_ofIsogeny`. It is the determinant of the
Frobenius matrix in the Weil-pairing proof of the Hasse bound.

* `TauCeti.Isogeny.Hom.pointMap_ofIsogeny_baseChangeFrobenius`: `π` acts on points as the
  `q`-power map on coordinates.
* `TauCeti.Isogeny.Hom.torsionLinearMap_ofIsogeny_baseChangeFrobenius_apply`: over an algebraic
  extension, `π` acts on `N`-torsion as the Frobenius automorphism.
* `TauCeti.Isogeny.Hom.det_torsionLinearMap_ofIsogeny_baseChangeFrobenius`: the determinant of
  the action of `π` on `E[N]` is `q` modulo `N`.

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.8.1 and III.8.6.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti.Isogeny.Hom

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K]
  (W : WeierstrassCurve.Affine F) [W.IsElliptic]

section Fintype

variable [Fintype F]

variable [Algebra.IsAlgebraic F K]

end Fintype

variable [Finite F] [IsSepClosed K] {N : ℕ}

/-- **The determinant of the action of the Frobenius on `E[N]` is `q = #F` modulo `N`**, over a
separably closed extension `K` of the finite base `F` in which `N` is invertible. -/
theorem det_torsionLinearMap_ofIsogeny_baseChangeFrobenius (hN : (N : K) ≠ 0) :
    LinearMap.det ((ofIsogeny (baseChangeFrobenius K W)).torsionLinearMap N) = Nat.card F := by
  have : NeZero N := ⟨by rintro rfl; exact hN Nat.cast_zero⟩
  rw [det_torsionLinearMap_ofIsogeny hN, baseChangeFrobenius_def]
  exact congrArg Nat.cast ((Isogeny.degree_map _ _).trans (degree_frobeniusIsogeny W))

end TauCeti.Isogeny.Hom

end
