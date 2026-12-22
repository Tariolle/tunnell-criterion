/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Wentao Li
-/
module

public import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Quotient
public import Mathlib.Algebra.Group.Subgroup.Map
public import TauCeti.LinearAlgebra.QuadraticForm.Radical
import Mathlib.Algebra.Group.Shrink
import Mathlib.Data.Fintype.Shrink
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic


/-!
A finite quadratic module is a finite abelian group equipped with a quadratic map to `ℚ/ℤ`.
It extends the finite bilinear module of its symmetric pairing, and the field `polar_eq_pairing'`
requires that stored pairing to be the polar form of the quadratic map, so the quadratic map
determines it. This file develops restriction, form negation, orthogonal products, morphisms,
isometries, quadratic-isotropic subgroups, and quadratic Lagrangians.

The convention is the half-norm convention used for discriminant forms: for an even integral
lattice the quadratic value of a dual class represented by `x` is `B(x, x) / 2` modulo `ℤ`, and
the polar pairing is therefore `B(x, y)` modulo `ℤ`.

* `TauCeti.FiniteQuadraticModule`: a finite abelian group with an `AddCircle (1 : ℚ)`-valued
  quadratic map.
* `TauCeti.FiniteQuadraticModule.ofQuadraticMap`: the finite quadratic module presented by a
  quadratic map on a finite abelian group.
* `TauCeti.FiniteQuadraticModule.toFiniteBilinearModule`: the canonical polar bilinear module.
* `TauCeti.FiniteQuadraticModule.Hom`: a quadratic-map-preserving additive homomorphism.
* `TauCeti.FiniteQuadraticModule.Isometry`: a quadratic-map isometric equivalence.
* `TauCeti.FiniteQuadraticModule.Isometry.ofEq`: the identity isometry between equal finite
  quadratic modules.
* `TauCeti.FiniteQuadraticModule.Isometry.ofSubsingleton`: the unique isometry between two trivial
  finite quadratic modules.
* `TauCeti.FiniteQuadraticModule.shrink` and `TauCeti.FiniteQuadraticModule.shrinkIsometry`:
  universe shrinking for finite quadratic modules and the canonical isometry back to the original
  module.
* `TauCeti.FiniteQuadraticModule.restrictTopIsometry`,
  `TauCeti.FiniteQuadraticModule.restrictCongr`,
  `TauCeti.FiniteQuadraticModule.restrictProdIsometry` and
  `TauCeti.FiniteQuadraticModule.Isometry.restrict`: the restriction to the whole group,
  restrictions to equal subgroups, the restriction of an orthogonal product to a product subgroup,
  and the restriction of an isometry to subgroups it carries onto each other.
* `TauCeti.FiniteQuadraticModule.Hom.toIsometryOfNondegenerate`: a morphism from a
  nondegenerate source of the same finite cardinality, packaged as an isometry.
* `TauCeti.FiniteQuadraticModule.two_nsmul_eq_zero_of_quadratic_add_self_eq_zero`: a
  nondegenerate module whose quadratic form takes values in `½ℤ/ℤ` is killed by `2`.
* `TauCeti.FiniteQuadraticModule.IsIsotropic`: quadratic isotropy of an additive subgroup.
* `TauCeti.FiniteQuadraticModule.isIsotropic_prod_iff`: quadratic isotropy of a product subgroup
  in an orthogonal direct sum is quadratic isotropy of each factor subgroup.
* `TauCeti.FiniteQuadraticModule.isIsotropic_zmultiples_iff`: a cyclic subgroup is quadratically
  isotropic exactly when its generator is.
* `TauCeti.FiniteQuadraticModule.IsLagrangian`: a quadratic-isotropic subgroup equal to its
  bilinear orthogonal complement.
* `TauCeti.FiniteQuadraticModule.orthogonalQuotient`: the quadratic module induced on
  `H^⊥ / H` by a quadratic-isotropic subgroup `H`.  Its underlying bilinear module is
  `TauCeti.FiniteBilinearModule.orthogonalQuotient`, as recorded by
  `TauCeti.FiniteQuadraticModule.orthogonalQuotient_toFiniteBilinearModule`.
* `TauCeti.FiniteQuadraticModule.orthogonalQuotientCongr`: the canonical isometry between the
  orthogonal quotients along equal subgroups.
* `TauCeti.FiniteQuadraticModule.Isometry.orthogonalQuotientEquiv`: transport of an orthogonal
  quotient along an isometry carrying one isotropic subgroup onto another.

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.1.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

universe u v

namespace TauCeti

/-- A finite abelian group equipped with a quadratic map to `ℚ/ℤ`.

The associated bilinear pairing is required to be the polar form, so the quadratic map determines
all pairing values. -/
structure FiniteQuadraticModule extends toFiniteBilinearModule : FiniteBilinearModule where
  /-- The `ℚ/ℤ`-valued quadratic map. -/
  quadratic : QuadraticMap ℤ toFiniteBilinearModule.carrier (AddCircle (1 : ℚ))
  /-- The polar form is the stored bilinear pairing. -/
  polar_eq_pairing' : ∀ x y,
    QuadraticMap.polar quadratic x y = toFiniteBilinearModule.pairing x y

namespace FiniteQuadraticModule

/-- A finite quadratic module coerces to its underlying type. -/
instance : CoeSort FiniteQuadraticModule (Type u) :=
  ⟨fun A ↦ A.toFiniteBilinearModule.carrier⟩

/-- **The finite quadratic module presented by a quadratic map** on a finite abelian group.  The
pairing is the polar form, which is what the structure demands anyway, so no data beyond the
quadratic map is needed.

Exposed for the same reason as `quotientOfLeQuadraticRadical`: so that its carrier reduces to the
given group and maps into or out of it are definable. -/
@[expose] def ofQuadraticMap {C : Type u} [AddCommGroup C] [Finite C]
    (q : QuadraticMap ℤ C (AddCircle (1 : ℚ))) : FiniteQuadraticModule where
  toFiniteBilinearModule := {
    carrier := C
    pairing := LinearMap.toAddMonoidHom'.comp q.polarBilin.toAddMonoidHom
    pairing_comm := fun x y ↦ QuadraticMap.polar_comm q x y }
  quadratic := q
  polar_eq_pairing' := fun _ _ ↦ (rfl)

variable (A : FiniteQuadraticModule)

/-- The polar of the quadratic map is the pairing of the underlying finite bilinear module. -/
@[simp]
theorem polar_eq_pairing (x y : A) :
    QuadraticMap.polar A.quadratic x y = A.toFiniteBilinearModule.pairing x y :=
  A.polar_eq_pairing' x y

/-- If `n` kills an element, then `2 * n` kills its quadratic value. -/
theorem two_mul_nsmul_quadratic_of_nsmul_eq_zero {n : ℕ} (x : A) (hx : n • x = 0) :
    (2 * n) • A.quadratic x = 0 := by
  rw [mul_nsmul, ← QuadraticMap.polar_self, polar_eq_pairing, ← map_nsmul, hx, map_zero]

/-- Twice the order of the underlying group kills every quadratic value. -/
theorem two_mul_natCard_nsmul_quadratic (x : A) :
    (2 * Nat.card A) • A.quadratic x = 0 :=
  A.two_mul_nsmul_quadratic_of_nsmul_eq_zero x (card_nsmul_eq_zero' (x := x))

/-- A finite quadratic module is nondegenerate when its polar pairing is nondegenerate. -/
abbrev IsNondegenerate : Prop := A.toFiniteBilinearModule.IsNondegenerate

/-! ## Morphisms and isometries -/

/-- A morphism of finite quadratic modules is an additive homomorphism preserving the quadratic
map.

This is Mathlib's `QuadraticMap.Isometry` applied to the stored quadratic maps. -/
abbrev Hom (A : FiniteQuadraticModule.{u}) (B : FiniteQuadraticModule.{v}) : Type (max u v) :=
  A.quadratic.Isometry B.quadratic

namespace Hom

variable {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
  {C : FiniteQuadraticModule}

/-- A morphism of finite quadratic modules preserves the canonical polar pairing. -/
@[simp]
theorem map_pairing (f : Hom A B) (x y : A) :
    B.toFiniteBilinearModule.pairing (f x) (f y) =
      A.toFiniteBilinearModule.pairing x y := by
  rw [← B.polar_eq_pairing, ← A.polar_eq_pairing]
  simp only [QuadraticMap.polar]
  rw [← map_add f, f.map_app, f.map_app, f.map_app]

end Hom

/-- An isometry of finite quadratic modules is Mathlib's isometric equivalence of their quadratic
maps. -/
abbrev Isometry (A : FiniteQuadraticModule.{u}) (B : FiniteQuadraticModule.{v}) : Type (max u v) :=
  A.quadratic.IsometryEquiv B.quadratic

namespace Isometry

variable {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}

/-- Applying a composite quadratic isometry applies its two factors in order. -/
@[simp]
theorem trans_apply {C : FiniteQuadraticModule} (f : Isometry A B) (g : Isometry B C) (x : A) :
    (f.trans g) x = g (f x) :=
  rfl

/-- The isometry between two finite quadratic modules with at most one element. -/
def ofSubsingleton [Subsingleton A] [Subsingleton B] : Isometry A B where
  toLinearEquiv := LinearEquiv.ofSubsingleton _ _
  map_app' x := by simp [Subsingleton.elim x 0]

/-- A quadratic isometry is, after forgetting bijectivity, a morphism. -/
def toHom (f : Isometry A B) : Hom A B :=
  f.toIsometry

/-- A quadratic isometry induces an isometry of the canonical polar bilinear modules. -/
def toFiniteBilinearModule (f : Isometry A B) :
    FiniteBilinearModule.Isometry A.toFiniteBilinearModule B.toFiniteBilinearModule where
  toAddEquiv := f.toLinearEquiv.toAddEquiv
  map_pairing' := f.toHom.map_pairing

/-- Nondegeneracy is invariant under quadratic isometry. -/
theorem isNondegenerate_iff (f : Isometry A B) : A.IsNondegenerate ↔ B.IsNondegenerate :=
  f.toFiniteBilinearModule.isNondegenerate_iff

end Isometry

namespace Hom

variable {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}

end Hom

namespace Isometry

variable {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}

end Isometry

/-! ## Canonical constructions -/

/-- Restrict a finite quadratic module to an additive subgroup.

No nondegeneracy conclusion is asserted: the polar pairing can become degenerate after
restriction. -/
@[expose] def restrict (H : AddSubgroup A) : FiniteQuadraticModule where
  toFiniteBilinearModule := A.toFiniteBilinearModule.restrict H
  quadratic := A.quadratic.restrict H.toIntSubmodule
  polar_eq_pairing' x y := by
    rw [FiniteBilinearModule.restrict_pairing, ← A.polar_eq_pairing]
    rfl

@[simp]
theorem restrict_quadratic (H : AddSubgroup A) (x : H) :
    (A.restrict H).quadratic x = A.quadratic x.val := by
  rfl


@[simp]
theorem restrict_pairing (H : AddSubgroup A) (x y : H) :
    (A.restrict H).toFiniteBilinearModule.pairing x y =
      A.toFiniteBilinearModule.pairing x.val y.val := by
  rfl

/-- Taking the polar bilinear module commutes with restriction. -/
@[simp]
theorem restrict_toFiniteBilinearModule (H : AddSubgroup A) :
    (A.restrict H).toFiniteBilinearModule = A.toFiniteBilinearModule.restrict H := by
  rfl

/-- Negate the quadratic map of a finite quadratic module. -/
@[expose] def neg : FiniteQuadraticModule where
  toFiniteBilinearModule := A.toFiniteBilinearModule.neg
  quadratic := -A.quadratic
  polar_eq_pairing' x y := by
    rw [FiniteBilinearModule.neg_pairing, ← A.polar_eq_pairing]
    exact QuadraticMap.polar_neg A.quadratic x y

@[simp]
theorem neg_quadratic (x : A) : A.neg.quadratic x = -A.quadratic x := by
  rfl


@[simp]
theorem neg_pairing (x y : A) :
    A.neg.toFiniteBilinearModule.pairing x y =
      -A.toFiniteBilinearModule.pairing x y := by
  rfl

/-- Taking the polar bilinear module commutes with form negation. -/
@[simp]
theorem neg_toFiniteBilinearModule :
    A.neg.toFiniteBilinearModule = A.toFiniteBilinearModule.neg := by
  rfl

/-- The orthogonal product of two finite quadratic modules.

Reducible, exactly as `TauCeti.FiniteBilinearModule.prod` is, so that the carrier of an orthogonal
product reduces to the product of the carriers and a subgroup of that product is a subgroup of the
orthogonal product without further coercion. -/
abbrev prod (B : FiniteQuadraticModule) : FiniteQuadraticModule where
  toFiniteBilinearModule := A.toFiniteBilinearModule.prod B.toFiniteBilinearModule
  quadratic := A.quadratic.prod B.quadratic
  polar_eq_pairing' x y := by
    rw [FiniteBilinearModule.prod_pairing, ← A.polar_eq_pairing, ← B.polar_eq_pairing]
    exact QuadraticMap.polar_prod A.quadratic B.quadratic x y

/-- Taking the polar bilinear module commutes with orthogonal products. -/
@[simp]
theorem prod_toFiniteBilinearModule (B : FiniteQuadraticModule) :
    (A.prod B).toFiniteBilinearModule =
      A.toFiniteBilinearModule.prod B.toFiniteBilinearModule := by
  rfl

/-! ## Quadratic forms with values in `½ℤ/ℤ` -/

/-! ## Quadratic isotropy -/

/-- A subgroup is quadratically isotropic when the quadratic map vanishes on it. -/
def IsIsotropic (H : AddSubgroup A) : Prop := ∀ x ∈ H, A.quadratic x = 0

/-- Quadratic isotropy of a subgroup, unfolded to its defining property. -/
theorem isIsotropic_def {H : AddSubgroup A} :
    A.IsIsotropic H ↔ ∀ x ∈ H, A.quadratic x = 0 :=
  Iff.rfl

/-- Quadratic isotropy implies bilinear isotropy for the polar pairing. -/
theorem IsIsotropic.toFiniteBilinearModule {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    A.toFiniteBilinearModule.IsIsotropic H := by
  rw [A.toFiniteBilinearModule.isIsotropic_iff_le_orthogonalComplement]
  intro x hx
  rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]
  intro y hy
  rw [← A.polar_eq_pairing]
  simp only [QuadraticMap.polar, hH x hx, hH y hy,
    hH (x + y) (H.add_mem hx hy), sub_zero]

/-! ## Quotients by isotropic subgroups -/

/-- A quadratic-isotropic subgroup contained in the radical of the polar pairing lies in the
radical of the quadratic map. This is the exact condition needed to descend the quadratic map to
the quotient. -/
theorem IsIsotropic.toIntSubmodule_le_quadraticRadical {K : AddSubgroup A}
    (hK : A.IsIsotropic K) (hKrad : K ≤ A.toFiniteBilinearModule.radical) :
    K.toIntSubmodule ≤ A.quadratic.radical := by
  intro x hx
  refine ⟨hK x hx, ?_⟩
  ext y
  rw [QuadraticMap.polarBilin_apply_apply, A.polar_eq_pairing, LinearMap.zero_apply]
  exact A.toFiniteBilinearModule.mem_radical_iff x |>.mp (hKrad hx) y

/-- A subgroup contained in the radical of the quadratic map is contained in the radical of the
polar pairing. -/
theorem le_radical_of_toIntSubmodule_le_quadraticRadical {K : AddSubgroup A}
    (hK : K.toIntSubmodule ≤ A.quadratic.radical) :
    K ≤ A.toFiniteBilinearModule.radical := by
  intro x hx
  rw [A.toFiniteBilinearModule.mem_radical_iff]
  intro y
  rw [← A.polar_eq_pairing, ← QuadraticMap.polarBilin_apply_apply, (hK hx).2,
    LinearMap.zero_apply]

/-- The finite quadratic module obtained by quotienting by a subgroup contained in the radical of
the quadratic map. That radical consists of the isotropic elements of the radical of the polar
pairing, so this is exactly the condition making the quadratic map descend.

The underlying bilinear module is the corresponding quotient of the polar pairing, while the
quadratic map is Mathlib's `QuadraticMap.lift`.

Exposed for the same reason as `FiniteBilinearModule.quotientOfLeRadical`: so that its carrier
reduces to the `Submodule` quotient and maps out of it are definable. -/
@[expose] noncomputable def quotientOfLeQuadraticRadical (K : AddSubgroup A)
    (hK : K.toIntSubmodule ≤ A.quadratic.radical) :
    FiniteQuadraticModule where
  toFiniteBilinearModule := A.toFiniteBilinearModule.quotientOfLeRadical K
    (A.le_radical_of_toIntSubmodule_le_quadraticRadical hK)
  quadratic := A.quadratic.lift K.toIntSubmodule hK
  polar_eq_pairing' x y := by
    unfold FiniteBilinearModule.quotientOfLeRadical
    induction x using Submodule.Quotient.induction_on with | H x =>
    induction y using Submodule.Quotient.induction_on with | H y =>
    -- Expose the two quotient lifts; their public representative lemmas then determine both sides.
    change (A.quadratic.lift K.toIntSubmodule hK)
          (Submodule.Quotient.mk x + Submodule.Quotient.mk y) -
        A.quadratic x - A.quadratic y =
      A.toFiniteBilinearModule.quotientOfLeRadicalBilin K
          (A.le_radical_of_toIntSubmodule_le_quadraticRadical hK)
        (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)
    rw [← Submodule.Quotient.mk_add, QuadraticMap.lift_mk,
      A.toFiniteBilinearModule.quotientOfLeRadicalBilin_mk]
    exact A.polar_eq_pairing x y

/-- The quotient map onto a quadratic quotient by a subgroup of the quadratic radical. -/
noncomputable def quotientOfLeQuadraticRadicalMk (K : AddSubgroup A)
    (hK : K.toIntSubmodule ≤ A.quadratic.radical) :
    A →+ A.quotientOfLeQuadraticRadical K hK :=
  K.toIntSubmodule.mkQ.toAddMonoidHom

/-- The quotient quadratic map is represented by the original quadratic map. -/
@[simp]
theorem quotientOfLeQuadraticRadical_quadratic_mk (K : AddSubgroup A)
    (hK : K.toIntSubmodule ≤ A.quadratic.radical) (x : A) :
    (A.quotientOfLeQuadraticRadical K hK).quadratic
      (A.quotientOfLeQuadraticRadicalMk K hK x) = A.quadratic x :=
  QuadraticMap.lift_mk hK x

/-- The quotient map onto a quadratic quotient is surjective. -/
theorem quotientOfLeQuadraticRadicalMk_surjective (K : AddSubgroup A)
    (hK : K.toIntSubmodule ≤ A.quadratic.radical) :
    Function.Surjective (A.quotientOfLeQuadraticRadicalMk K hK) :=
  K.toIntSubmodule.mkQ_surjective

/-- A representative has zero class in a quadratic quotient exactly when it belongs to the
subgroup being divided out. -/
@[simp]
theorem quotientOfLeQuadraticRadicalMk_eq_zero_iff (K : AddSubgroup A)
    (hK : K.toIntSubmodule ≤ A.quadratic.radical) (x : A) :
    A.quotientOfLeQuadraticRadicalMk K hK x = 0 ↔ x ∈ K := by
  -- Expose the canonical quotient map to apply Mathlib's zero-class criterion.
  change Submodule.Quotient.mk x = 0 ↔ x ∈ K.toIntSubmodule
  exact Submodule.Quotient.mk_eq_zero K.toIntSubmodule

/-- Taking the polar bilinear module commutes with quotienting by a subgroup of the quadratic
radical. -/
@[simp]
theorem quotientOfLeQuadraticRadical_toFiniteBilinearModule (K : AddSubgroup A)
    (hK : K.toIntSubmodule ≤ A.quadratic.radical) :
    (A.quotientOfLeQuadraticRadical K hK).toFiniteBilinearModule =
      A.toFiniteBilinearModule.quotientOfLeRadical K
        (A.le_radical_of_toIntSubmodule_le_quadraticRadical hK) := by
  rfl

/-! ### The induced quadratic form on `H^⊥ / H` -/

/-- The elements of `H` lying in `H^⊥`, viewed as a subgroup of `H^⊥`. When `H ≤ H^⊥`, this
intersection is a copy of all of `H`. -/
def subgroupInOrthogonalComplement (H : AddSubgroup A) :
    AddSubgroup (A.toFiniteBilinearModule.orthogonalComplement H) :=
  H.addSubgroupOf (A.toFiniteBilinearModule.orthogonalComplement H)

/-- Membership in `H ∩ H^⊥`, viewed inside `H^⊥`, is membership of the underlying element in
`H`. -/
@[simp]
theorem mem_subgroupInOrthogonalComplement_iff (H : AddSubgroup A)
    (x : A.toFiniteBilinearModule.orthogonalComplement H) :
    x ∈ A.subgroupInOrthogonalComplement H ↔ (x : A) ∈ H :=
  Iff.rfl

/-- The copy of a quadratic-isotropic subgroup in its orthogonal complement remains
quadratic-isotropic for the restricted form. -/
theorem isIsotropic_subgroupInOrthogonalComplement {H : AddSubgroup A}
    (hH : A.IsIsotropic H) :
    (A.restrict (A.toFiniteBilinearModule.orthogonalComplement H)).IsIsotropic
      (A.subgroupInOrthogonalComplement H) := by
  intro x hx
  exact hH x.val (A.mem_subgroupInOrthogonalComplement_iff H x |>.mp hx)

/-- The copy of a quadratic-isotropic subgroup in its orthogonal complement lies in the radical of
the quadratic map restricted to that complement. -/
theorem subgroupInOrthogonalComplement_le_quadraticRadical {H : AddSubgroup A}
    (hH : A.IsIsotropic H) :
    (A.subgroupInOrthogonalComplement H).toIntSubmodule ≤
      (A.restrict (A.toFiniteBilinearModule.orthogonalComplement H)).quadratic.radical :=
  IsIsotropic.toIntSubmodule_le_quadraticRadical _
    (A.isIsotropic_subgroupInOrthogonalComplement hH)
    (A.toFiniteBilinearModule.addSubgroupOf_orthogonalComplement_le_radical_restrict H)

/-- The finite quadratic module induced on `H^⊥ / H` by a quadratic-isotropic subgroup `H`.

The form is first restricted to `H^⊥`; the copy of `H` there lies in the radical of the restricted
quadratic map, so the restricted form descends to the quotient.

Exposed for the same reason as `quotientOfLeQuadraticRadical`: so that its carrier reduces to the
`Submodule` quotient and maps out of it are definable. -/
@[expose] noncomputable def orthogonalQuotient (H : AddSubgroup A) (hH : A.IsIsotropic H) :
    FiniteQuadraticModule :=
  (A.restrict (A.toFiniteBilinearModule.orthogonalComplement H)).quotientOfLeQuadraticRadical
    (A.subgroupInOrthogonalComplement H)
    (A.subgroupInOrthogonalComplement_le_quadraticRadical hH)

/-- **The underlying bilinear module of a quadratic orthogonal quotient** is the bilinear
orthogonal quotient.  Both are the restriction of the form to `H^⊥` divided by the copy of `H`
inside it, so the two constructions agree. -/
@[simp]
theorem orthogonalQuotient_toFiniteBilinearModule (H : AddSubgroup A) (hH : A.IsIsotropic H) :
    (A.orthogonalQuotient H hH).toFiniteBilinearModule =
      A.toFiniteBilinearModule.orthogonalQuotient H := (rfl)

/-- The quotient map from `H^⊥` onto its induced quadratic quotient. -/
noncomputable def orthogonalQuotientMk (H : AddSubgroup A) (hH : A.IsIsotropic H) :
    A.toFiniteBilinearModule.orthogonalComplement H →+
      A.orthogonalQuotient H hH :=
  quotientOfLeQuadraticRadicalMk
    (A.restrict (A.toFiniteBilinearModule.orthogonalComplement H))
    (A.subgroupInOrthogonalComplement H)
    (A.subgroupInOrthogonalComplement_le_quadraticRadical hH)

/-- The quadratic form on `H^⊥ / H` is represented by the original quadratic form. -/
@[simp]
theorem orthogonalQuotient_quadratic_mk (H : AddSubgroup A) (hH : A.IsIsotropic H)
    (x : A.toFiniteBilinearModule.orthogonalComplement H) :
    (A.orthogonalQuotient H hH).quadratic (A.orthogonalQuotientMk H hH x) =
      A.quadratic x.val :=
  quotientOfLeQuadraticRadical_quadratic_mk
    (A.restrict (A.toFiniteBilinearModule.orthogonalComplement H))
    (A.subgroupInOrthogonalComplement H)
    (A.subgroupInOrthogonalComplement_le_quadraticRadical hH) x

/-- The quotient map from `H^⊥` is surjective. -/
theorem orthogonalQuotientMk_surjective (H : AddSubgroup A) (hH : A.IsIsotropic H) :
    Function.Surjective (A.orthogonalQuotientMk H hH) :=
  quotientOfLeQuadraticRadicalMk_surjective
    (A.restrict (A.toFiniteBilinearModule.orthogonalComplement H))
    (A.subgroupInOrthogonalComplement H)
    (A.subgroupInOrthogonalComplement_le_quadraticRadical hH)

/-- An element of `H^⊥` has zero class in `H^⊥ / H` exactly when it lies in `H`. -/
@[simp]
theorem orthogonalQuotientMk_eq_zero_iff (H : AddSubgroup A) (hH : A.IsIsotropic H)
    (x : A.toFiniteBilinearModule.orthogonalComplement H) :
    A.orthogonalQuotientMk H hH x = 0 ↔ (x : A) ∈ H :=
  quotientOfLeQuadraticRadicalMk_eq_zero_iff
    (A.restrict (A.toFiniteBilinearModule.orthogonalComplement H))
    (A.subgroupInOrthogonalComplement H)
    (A.subgroupInOrthogonalComplement_le_quadraticRadical hH) x

/-- **Nondegeneracy of the orthogonal quotient.** The quadratic module induced on `H^⊥ / H` is
nondegenerate exactly when `H` contains the radical of the polar bilinear module of `A`. -/
theorem isNondegenerate_orthogonalQuotient_iff (H : AddSubgroup A) (hH : A.IsIsotropic H) :
    (A.orthogonalQuotient H hH).IsNondegenerate ↔ A.toFiniteBilinearModule.radical ≤ H := by
  rw [FiniteQuadraticModule.IsNondegenerate, A.orthogonalQuotient_toFiniteBilinearModule H hH]
  exact A.toFiniteBilinearModule.isNondegenerate_orthogonalQuotient_iff H

/-- If `A` is nondegenerate, the quadratic module induced on `H^⊥ / H` is nondegenerate. -/
theorem IsNondegenerate.isNondegenerate_orthogonalQuotient (hA : A.IsNondegenerate)
    {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    (A.orthogonalQuotient H hH).IsNondegenerate :=
  (A.isNondegenerate_orthogonalQuotient_iff H hH).mpr (hA.radical_eq_bot ▸ bot_le)

/-- For nondegenerate `A`, the order of `H^⊥ / H` multiplied by `|H|²` is `|A|`. -/
theorem IsNondegenerate.card_orthogonalQuotient_mul_card_sq (hA : A.IsNondegenerate)
    {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    Nat.card (A.orthogonalQuotient H hH) * Nat.card H ^ 2 = Nat.card A := by
  simpa only [A.orthogonalQuotient_toFiniteBilinearModule H hH] using
    (FiniteBilinearModule.IsNondegenerate.card_orthogonalQuotient_mul_card_sq
      A.toFiniteBilinearModule hA hH.toFiniteBilinearModule)

/-! ### Transport of an orthogonal quotient along an isometry -/

namespace Isometry

variable {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}

end Isometry

end FiniteQuadraticModule

end TauCeti
