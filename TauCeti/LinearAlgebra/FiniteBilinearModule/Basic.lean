/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import TauCeti.Algebra.Module.CharacterModule
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Pi


/-!
A finite abelian group equipped with a symmetric biadditive pairing into `ℚ/ℤ`.  The pairing
is stored as its adjoint into Mathlib's `CharacterModule`; nondegeneracy asserts that this
adjoint is bijective.

This file provides the basic constructions needed for discriminant forms: morphisms, isometries,
restriction, form negation, orthogonal direct sums, radicals, orthogonal complements, isotropic
elements, isotropic subgroups, and Lagrangians. Nondegeneracy remains a predicate because
restriction to a subgroup can be degenerate.

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.2.
* W. Ebeling, *Lattices and Codes*, Chapter 1.

* `TauCeti.FiniteBilinearModule`: a finite abelian group with a symmetric `ℚ/ℤ`-valued pairing.
* `TauCeti.FiniteBilinearModule.toBilin`: the pairing as a `ℤ`-bilinear map.
* `TauCeti.FiniteBilinearModule.IsNondegenerate`: bijectivity of the adjoint pairing.
* `TauCeti.FiniteBilinearModule.Hom`: a pairing-preserving additive homomorphism.
* `TauCeti.FiniteBilinearModule.Isometry`: a pairing-preserving additive equivalence.
* `TauCeti.FiniteBilinearModule.adjointEquiv`: the adjoint pairing of a nondegenerate module as an
  additive equivalence with its character module.
* `TauCeti.FiniteBilinearModule.restrict`: the restriction of the pairing to a subgroup, with
  `TauCeti.FiniteBilinearModule.restrictHom` the inclusion into the ambient module.
* `TauCeti.FiniteBilinearModule.neg`: the module with the negated pairing.
* `TauCeti.FiniteBilinearModule.prod`: the orthogonal direct sum of two modules.
* `TauCeti.FiniteBilinearModule.radical`: the kernel of the adjoint pairing.
* `TauCeti.FiniteBilinearModule.Isometry.restrict`: an isometry carrying one subgroup onto another
  restricts to an isometry of the restrictions.
* `TauCeti.FiniteBilinearModule.Isometry.prod`: the orthogonal direct sum of two isometries.
* `TauCeti.FiniteBilinearModule.orthogonalComplement`: the orthogonal complement of a subgroup.
* `TauCeti.FiniteBilinearModule.IsIsotropicElem`: vanishing of the self-pairing on an element.
* `TauCeti.FiniteBilinearModule.IsIsotropic`: vanishing of the pairing on a subgroup.
* `TauCeti.FiniteBilinearModule.IsLagrangian`: equality with the orthogonal complement.

* `TauCeti.FiniteBilinearModule.radical_restrict`: the radical of a restricted pairing is
  the part of the orthogonal complement lying in the subgroup.
* `TauCeti.FiniteBilinearModule.Isometry.map_orthogonalComplement`: an isometry carries
  orthogonal complements to orthogonal complements.
* `TauCeti.FiniteBilinearModule.Isometry.orthogonalComplement_comap`: the inverse image of an
  orthogonal complement under an isometry is the orthogonal complement of the inverse image.
* `TauCeti.FiniteBilinearModule.Isometry.orthogonalComplementEquiv`: the induced equivalence
  between corresponding orthogonal complements.
* `TauCeti.FiniteBilinearModule.Hom.isIsotropic_map_iff`: the image of a subgroup under a
  morphism is isotropic exactly when the subgroup is; `Isometry.isIsotropic_map_iff` is the form
  for an isometry's additive equivalence.
* `TauCeti.FiniteBilinearModule.Isometry.isIsotropic_comap_iff`: an isometry transports
  isotropic subgroups by inverse image.
* `TauCeti.FiniteBilinearModule.Isometry.isLagrangian_map_iff`: an isometry transports Lagrangian
  subgroups.
* `TauCeti.FiniteBilinearModule.isIsotropic_prod_iff`: isotropy of a product subgroup in an
  orthogonal direct sum is isotropy of each factor subgroup.
-/

public section

namespace TauCeti

universe u v w x

/-- A finite abelian group equipped with a symmetric biadditive pairing into `ℚ/ℤ`.

The pairing is stored as its adjoint `A →+ CharacterModule A`, so biadditivity is part of its
type. -/
structure FiniteBilinearModule where
  /-- The underlying finite abelian group. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [finite : Finite carrier]
  /-- The adjoint of the bilinear pairing. -/
  pairing : carrier →+ CharacterModule carrier
  /-- The pairing is symmetric. -/
  pairing_comm : ∀ x y, pairing x y = pairing y x

attribute [instance] FiniteBilinearModule.addCommGroup FiniteBilinearModule.finite

namespace FiniteBilinearModule

/-- A finite bilinear module coerces to its underlying type. -/
instance : CoeSort FiniteBilinearModule (Type u) := ⟨FiniteBilinearModule.carrier⟩

variable (A : FiniteBilinearModule)

/-- The pairing of `0` with any element is zero. -/
theorem pairing_zero_left (x : A) : A.pairing 0 x = 0 := by
  rw [map_zero]
  rfl

/-- The pairing of any element with `0` is zero. -/
@[simp]
theorem pairing_zero_right (x : A) : A.pairing x 0 = 0 := map_zero _

/-- The pairing is additive in its first argument. -/
theorem pairing_add_left (x y z : A) : A.pairing (x + y) z = A.pairing x z + A.pairing y z :=
  DFunLike.congr_fun (map_add A.pairing x y) z

/-- The pairing is additive in its second argument. -/
@[simp]
theorem pairing_add_right (x y z : A) : A.pairing x (y + z) = A.pairing x y + A.pairing x z :=
  map_add (A.pairing x) y z

/-- The bilinear pairing associated to a finite bilinear module, viewed as a `ℤ`-bilinear map. -/
def toBilin : A →ₗ[ℤ] A →ₗ[ℤ] AddCircle (1 : ℚ) :=
  LinearMap.mk₂' ℤ ℤ (fun x y ↦ A.pairing x y)
    (fun x y z ↦ A.pairing_add_left x y z)
    (fun r x y ↦ by rw [A.pairing_comm (r • x) y, map_zsmul, A.pairing_comm y x])
    (fun x y z ↦ A.pairing_add_right x y z)
    (fun r x y ↦ map_zsmul (A.pairing x) r y)

/-- The `ℤ`-bilinear map `toBilin` evaluates to the pairing. -/
@[simp]
theorem toBilin_apply (x y : A) : A.toBilin x y = A.pairing x y := by
  rfl

/-- The bilinear map `toBilin` is reflexive: a pairing that vanishes in one order vanishes in the
other. -/
theorem isRefl_toBilin : A.toBilin.IsRefl := fun x y h ↦ by
  rw [toBilin_apply, A.pairing_comm, ← toBilin_apply]
  exact h

/-- A finite bilinear module is nondegenerate when its adjoint pairing is bijective. -/
def IsNondegenerate : Prop := Function.Bijective A.pairing

/-- An injective pairing on a finite module is nondegenerate by finite duality. -/
theorem isNondegenerate_of_injective (hA : Function.Injective A.pairing) : A.IsNondegenerate :=
  (Nat.bijective_iff_injective_and_card A.pairing).2 ⟨hA, (natCard_characterModule A).symm⟩

/-- Nondegeneracy is equivalent to injectivity of the adjoint pairing for a finite module. -/
theorem isNondegenerate_iff_injective : A.IsNondegenerate ↔ Function.Injective A.pairing :=
  ⟨And.left, A.isNondegenerate_of_injective⟩

/-- The adjoint pairing of a nondegenerate finite module is injective. -/
theorem IsNondegenerate.injective (hA : A.IsNondegenerate) : Function.Injective A.pairing :=
  hA.1

/-- The adjoint pairing of a nondegenerate finite module is bijective. -/
theorem IsNondegenerate.bijective (hA : A.IsNondegenerate) : Function.Bijective A.pairing :=
  hA

/-! ## Morphisms and isometries -/

/-- A morphism of finite bilinear modules is a pairing-preserving additive homomorphism. -/
structure Hom (A : FiniteBilinearModule.{u}) (B : FiniteBilinearModule.{v}) where
  /-- The underlying additive homomorphism. -/
  toAddMonoidHom : A →+ B
  /-- The homomorphism preserves the bilinear pairing. -/
  map_pairing' : ∀ x y, B.pairing (toAddMonoidHom x) (toAddMonoidHom y) = A.pairing x y

namespace Hom

variable {A : FiniteBilinearModule.{u}} {B : FiniteBilinearModule.{v}}
  {C : FiniteBilinearModule.{w}}

/-- A morphism of finite bilinear modules coerces to a function between the underlying groups. -/
instance : FunLike (Hom A B) A B where
  coe f := f.toAddMonoidHom
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- The underlying additive homomorphism of a morphism has the same underlying function. -/
@[simp]
theorem coe_toAddMonoidHom (f : Hom A B) : ⇑f.toAddMonoidHom = f := rfl

end Hom

/-- An isometry of finite bilinear modules is an additive equivalence preserving the pairing. -/
structure Isometry (A : FiniteBilinearModule.{u}) (B : FiniteBilinearModule.{v}) where
  /-- The underlying additive equivalence. -/
  toAddEquiv : A ≃+ B
  /-- The equivalence preserves the bilinear pairing. -/
  map_pairing' : ∀ x y, B.pairing (toAddEquiv x) (toAddEquiv y) = A.pairing x y

namespace Isometry

variable {A : FiniteBilinearModule.{u}} {B : FiniteBilinearModule.{v}}
  {C : FiniteBilinearModule.{w}}

/-- An isometry is determined by its underlying additive equivalence. -/
theorem toAddEquiv_injective : Function.Injective (toAddEquiv : Isometry A B → A ≃+ B)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- An isometry of finite bilinear modules coerces to an equivalence of the underlying groups. -/
instance : EquivLike (Isometry A B) A B where
  coe f := f.toAddEquiv
  inv f := f.toAddEquiv.symm
  left_inv f := f.toAddEquiv.left_inv
  right_inv f := f.toAddEquiv.right_inv
  coe_injective' _ _ h _ := toAddEquiv_injective (DFunLike.coe_injective h)

/-- The underlying additive equivalence of an isometry has the same underlying function. -/
@[simp]
theorem coe_toAddEquiv (f : Isometry A B) : ⇑f.toAddEquiv = f := rfl

/-- An isometry preserves the pairing. -/
@[simp]
theorem map_pairing (f : Isometry A B) (x y : A) : B.pairing (f x) (f y) = A.pairing x y :=
  f.map_pairing' x y

/-- The inverse of an isometry. -/
def symm (f : Isometry A B) : Isometry B A where
  toAddEquiv := f.toAddEquiv.symm
  map_pairing' x y := by
    have := (f.map_pairing' (f.toAddEquiv.symm x) (f.toAddEquiv.symm y)).symm
    simpa using this

/-- Nondegeneracy transfers along an isometry. -/
theorem isNondegenerate (f : Isometry A B) (hA : A.IsNondegenerate) : B.IsNondegenerate := by
  rw [B.isNondegenerate_iff_injective]
  intro x y hxy
  obtain ⟨x, rfl⟩ := (EquivLike.surjective f) x
  obtain ⟨y, rfl⟩ := (EquivLike.surjective f) y
  apply congrArg f
  apply hA.injective
  ext z
  have h := DFunLike.congr_fun hxy (f z)
  simpa only [map_pairing] using h

/-- Nondegeneracy is invariant under isometry. -/
theorem isNondegenerate_iff (f : Isometry A B) : A.IsNondegenerate ↔ B.IsNondegenerate :=
  ⟨f.isNondegenerate, f.symm.isNondegenerate⟩

end Isometry

namespace Hom

variable {A : FiniteBilinearModule.{u}} {B : FiniteBilinearModule.{v}}

end Hom

namespace Isometry

variable {A : FiniteBilinearModule.{u}} {B : FiniteBilinearModule.{v}}

end Isometry

/-- Restrict a finite bilinear module to an additive subgroup.

No nondegeneracy conclusion is asserted: a subgroup of a nondegenerate module can have a
degenerate restricted pairing. -/
abbrev restrict (H : AddSubgroup A) : FiniteBilinearModule where
  carrier := H
  pairing := (A.pairing.comp H.subtype).compl₂ H.subtype
  pairing_comm x y := A.pairing_comm x.val y.val

/-- The restricted pairing pairs elements of the subgroup as elements of the whole module. -/
theorem restrict_pairing (H : AddSubgroup A) (x y : H) :
    (restrict A H).pairing x y = A.pairing x.val y.val := (rfl)

/-- Negate the pairing of a finite bilinear module. -/
abbrev neg : FiniteBilinearModule where
  carrier := A
  pairing := -A.pairing
  pairing_comm x y := congrArg Neg.neg (A.pairing_comm x y)

/-- The negated module pairs elements by the negated pairing. -/
theorem neg_pairing (x y : A) : A.neg.pairing x y = -A.pairing x y := (rfl)

/-- The orthogonal direct sum of two finite bilinear modules. -/
abbrev prod (B : FiniteBilinearModule) : FiniteBilinearModule where
  carrier := A.carrier × B.carrier
  pairing :=
    (A.pairing.comp (AddMonoidHom.fst _ _)).compl₂ (AddMonoidHom.fst _ _) +
      (B.pairing.comp (AddMonoidHom.snd _ _)).compl₂ (AddMonoidHom.snd _ _)
  pairing_comm := fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ↦
    congrArg₂ (· + ·) (A.pairing_comm x₁ y₁) (B.pairing_comm x₂ y₂)

/-- The orthogonal direct sum pairs componentwise and adds the two pairings. -/
theorem prod_pairing (B : FiniteBilinearModule) (x y : A.carrier × B.carrier) :
    (prod A B).pairing x y = A.pairing x.1 y.1 + B.pairing x.2 y.2 :=
  rfl

section IsometryProd

variable {A : FiniteBilinearModule.{u}} {B : FiniteBilinearModule.{v}}
  {C : FiniteBilinearModule.{w}} {D : FiniteBilinearModule.{x}}

end IsometryProd

/-- The radical is the kernel of the adjoint pairing. -/
def radical : AddSubgroup A := A.pairing.ker

/-- An element lies in the radical exactly when it pairs trivially with every element. -/
@[simp]
theorem mem_radical_iff (x : A) : x ∈ A.radical ↔ ∀ y, A.pairing x y = 0 := by
  rw [radical, AddMonoidHom.mem_ker]
  exact DFunLike.ext_iff

/-- A finite bilinear module is nondegenerate if and only if its radical is trivial. -/
theorem isNondegenerate_iff_radical_eq_bot : A.IsNondegenerate ↔ A.radical = ⊥ :=
  A.isNondegenerate_iff_injective.trans A.pairing.ker_eq_bot_iff.symm

/-- The radical of a nondegenerate finite bilinear module is trivial. -/
theorem IsNondegenerate.radical_eq_bot (hA : A.IsNondegenerate) : A.radical = ⊥ :=
  A.isNondegenerate_iff_radical_eq_bot.mp hA

/-- The orthogonal complement of a subgroup consists of the elements pairing trivially with it. -/
def orthogonalComplement (H : AddSubgroup A) : AddSubgroup A :=
  (H.toIntSubmodule.orthogonalBilin A.toBilin).toAddSubgroup

/-- An element lies in the orthogonal complement of `H` exactly when it pairs trivially with every
element of `H`. -/
@[simp]
theorem mem_orthogonalComplement_iff (H : AddSubgroup A) (x : A) :
    x ∈ A.orthogonalComplement H ↔ ∀ y ∈ H, A.pairing x y = 0 := by
  rw [orthogonalComplement, Submodule.mem_toAddSubgroup, Submodule.mem_orthogonalBilin]
  simp_rw [toBilin_apply, A.pairing_comm]
  exact ⟨fun h y hy ↦ h y hy, fun h y hy ↦ h y hy⟩

/-- **The radical of a restricted pairing.** Restricting the pairing of `A` to a subgroup `S`
makes degenerate exactly the vectors of `S` which are orthogonal to all of `S`. -/
@[simp]
theorem radical_restrict (S : AddSubgroup A) :
    (A.restrict S).radical = (A.orthogonalComplement S).addSubgroupOf S := by
  ext x
  rw [mem_radical_iff, AddSubgroup.mem_addSubgroupOf, A.mem_orthogonalComplement_iff]
  exact ⟨fun hx y hy ↦ by simpa only [A.restrict_pairing S] using hx ⟨y, hy⟩,
    fun hx y ↦ by simpa only [A.restrict_pairing S] using hx y.val y.property⟩

/-- Every subgroup is contained in its double orthogonal complement. -/
theorem le_orthogonalComplement_orthogonalComplement (H : AddSubgroup A) :
    H ≤ A.orthogonalComplement (A.orthogonalComplement H) := by
  intro x hx
  have h := Submodule.le_orthogonalBilin_orthogonalBilin (S := H.toIntSubmodule) A.isRefl_toBilin
  rw [← Submodule.toAddSubgroup_toIntSubmodule (H.toIntSubmodule.orthogonalBilin A.toBilin)] at h
  exact h hx


/-- An element of a finite bilinear module is isotropic when its self-pairing vanishes. -/
def IsIsotropicElem (x : A) : Prop := A.pairing x x = 0

/-- An element in an orthogonal product is isotropic if and only if the sum of its component
pairings vanishes. -/
@[simp]
theorem isIsotropicElem_prod (B : FiniteBilinearModule) (x : A) (y : B) :
    (A.prod B).IsIsotropicElem (x, y) ↔ A.pairing x x + B.pairing y y = 0 := by
  rfl

/-- A subgroup is bilinearly isotropic when the pairing vanishes on the subgroup square. -/
def IsIsotropic (H : AddSubgroup A) : Prop := ∀ x ∈ H, ∀ y ∈ H, A.pairing x y = 0

/-- Isotropy is equivalently inclusion in the orthogonal complement. -/
theorem isIsotropic_iff_le_orthogonalComplement (H : AddSubgroup A) :
    A.IsIsotropic H ↔ H ≤ A.orthogonalComplement H := by
  simp only [IsIsotropic, SetLike.le_def, mem_orthogonalComplement_iff]

end FiniteBilinearModule

end TauCeti
