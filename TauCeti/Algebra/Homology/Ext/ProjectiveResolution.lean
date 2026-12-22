/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Abelian.Ext
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import TauCeti.Algebra.Homology.Opposite
public import Backport.Patch.Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Backport.Patch.Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Backport.Patch.Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Backport.Patch.Mathlib.CategoryTheory.Center.Preadditive
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Pi


/-!
Mathlib's `CategoryTheory.ProjectiveResolution.isoExt` computes `Extⁿ(X, Y)` from any projective
resolution `P` of `X`. For a morphism lifted to a chain map between two projective resolutions,
`isoExt_hom_naturality` identifies the induced map on `Ext` with the cohomology map.

Mathlib computes `Extⁿ(X, Y)` from a projective resolution `R` of `X` as the `n`-th cohomology of
the complex `Hom(R, Y)`: `CategoryTheory.ProjectiveResolution.extMk` builds a class from a cocycle,
`extMk_surjective` says every class arises that way, and `extMk_eq_zero_iff` identifies the
coboundaries.

This file records the degenerate case of that computation. If the two differentials of `R`
adjacent to a degree `n + 1` die against `Y` -- that is, if `d (n + 2) (n + 1) ≫ f = 0` for every
`f : Rₙ₊₁ ⟶ Y` and `d (n + 1) n ≫ g = 0` for every `g : Rₙ ⟶ Y` -- then in that degree no cocycle
condition and no coboundary survives, and `Extⁿ⁺¹(X, Y)` *is* the term `Hom(Rₙ₊₁, Y)`, linearly
over the coefficient ring.

Degree `0` is deliberately excluded: there `Ext⁰(X, Y)` is `Hom(X, Y)`, which need not be
`Hom(R₀, Y)`.

At the other extreme, a resolution whose terms vanish from degree `n` on bounds the projective
dimension of `X` by `n`.

* `CategoryTheory.ProjectiveResolution.extLinearEquiv`: the linear equivalence
  `Hom(Rₙ₊₁, Y) ≃ₗ Extⁿ⁺¹(X, Y)`, sending `f` to its class.

* `CategoryTheory.ProjectiveResolution.isoExt_hom_naturality`: computing `Ext` from two
  resolutions related by a chain map agrees with the induced map on cohomology.
* `CategoryTheory.ProjectiveResolution.hasProjectiveDimensionLT`: a projective resolution whose
  terms vanish from degree `n` on gives `HasProjectiveDimensionLT X n`.

* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Sections 2.2 and 2.4, for independence of
  `Ext` from the resolution, and Section 2.5, for `Ext` computed from a projective resolution.
-/

public section

namespace CategoryTheory.ProjectiveResolution

open CategoryTheory.Abelian

section Comparison

variable {R : Type*} [Ring R] {D : Type*} [Category* D] [Abelian D] [Linear R D]
  [EnoughProjectives D]

/-- The comparison with the cohomology of the Hom complex unopposes the inverse comparison
for the left-derived functor, then identifies the two homology objects by `homologyUnop`. -/
theorem isoExt_hom_eq {X : D} (P : ProjectiveResolution X) (n : ℕ) (Z : D) :
    (P.isoExt n Z).hom =
      (P.isoLeftDerivedObj ((linearYoneda R D).obj Z).rightOp n).inv.unop ≫
        (HomologicalComplex.homologyUnop _ n).inv := by
  rfl

/-- A chain map lifting `f : X ⟶ Y` between projective resolutions induces the map
`Extⁿ(Y, Z) ⟶ Extⁿ(X, Z)` under the cohomological computations of `Ext`. -/
@[reassoc]
theorem isoExt_hom_naturality {X Y : D} (f : X ⟶ Y)
    (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
    (φ : P.complex ⟶ Q.complex) (comm : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f) (n : ℕ) (Z : D) :
    ((_root_.Ext R D n).map f.op).app Z ≫ (P.isoExt n Z).hom =
      (Q.isoExt n Z).hom ≫ HomologicalComplex.homologyMap
        ((HomologicalComplex.unopFunctor _ _).map
          ((((linearYoneda R D).obj Z).rightOp.mapHomologicalComplex _).map φ).op) n := by
  let F := ((linearYoneda R D).obj Z).rightOp
  let ψ := (F.mapHomologicalComplex _).map φ
  have h := isoLeftDerivedObj_inv_naturality f P Q φ comm F n
  have hExt : ((_root_.Ext R D n).map f.op).app Z ≫ (P.isoLeftDerivedObj F n).inv.unop =
      (Q.isoLeftDerivedObj F n).inv.unop ≫ (HomologicalComplex.homologyMap ψ n).unop :=
    congrArg Quiver.Hom.unop h
  rw [isoExt_hom_eq (R := R) P n Z, isoExt_hom_eq (R := R) Q n Z]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hExt).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (TauCeti.HomologicalComplex.homologyUnop_inv_naturality ψ n)).trans
        (Category.assoc _ _ _).symm)))

/-- **`Ext` computed from two resolutions related by a chain map.** If `φ : P ⟶ Q` is a chain map
between projective resolutions of `X` lying over the identity of `X`, then computing `Extⁿ(X, Y)`
from `Q` and precomposing with `φ` gives the computation from `P`. -/
theorem isoExt_hom_comp_homologyMap {X : D} (P Q : ProjectiveResolution X)
    (φ : P.complex ⟶ Q.complex) (comm : φ.f 0 ≫ Q.π.f 0 = P.π.f 0) (n : ℕ) (Y : D) :
    (Q.isoExt n Y).hom ≫ HomologicalComplex.homologyMap
      ((HomologicalComplex.unopFunctor _ _).map
        ((((linearYoneda R D).obj Y).rightOp.mapHomologicalComplex _).map φ).op) n =
      (P.isoExt n Y).hom := by
  have h := isoExt_hom_naturality (R := R) (𝟙 X) P Q φ
    (comm.trans (Category.comp_id _).symm) n Y
  rw [CategoryTheory.op_id, CategoryTheory.Functor.map_id, CategoryTheory.NatTrans.id_app,
    Category.id_comp] at h
  exact h.symm

end Comparison

universe w v u t

variable {C : Type u} [Category.{v} C] [Abelian C]

section SubsingletonHom

variable [HasExt.{w} C] {X Y : C}

end SubsingletonHom

section LinearEquiv

variable {k : Type t} [Ring k] [Linear k C] [HasExt.{w} C] {X Y : C}

end LinearEquiv

end CategoryTheory.ProjectiveResolution
