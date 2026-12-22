/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic


/-!
This file adds, on top of the formal Weil divisor group, **principal divisors**, the **divisor class
group** `Cl(X)`, and the abstract degree-zero subgroup `Pic⁰`.

The geometric input is packaged as an `OrderSystem`: a family of `ℤ`-valued order-of-vanishing
homomorphisms `ord x : G →+ ℤ` indexed by the points `X`, with the finiteness condition that
each `g : G` has nonzero order at only finitely many points. Instantiating `G` with
`Additive Kˣ` for the multiplicative group of a function field, `ord x` is the order of
vanishing `ord_x(f)` of a rational function `f` at the point `x`, and the principal divisor of
`f` is the finite formal sum `Σ_x ord_x(f) · [x]`. The finiteness condition is exactly the
statement that a rational function has zeros and poles at only finitely many points.

From this data we build:

* `OrderSystem.principalDivisor` and `OrderSystem.principalHom`, the principal divisor of a
  function and its packaging as a homomorphism `G →+ WeilDivisor X`;
* `OrderSystem.principalSubgroup`, the subgroup of principal divisors, and
  `OrderSystem.LinearlyEquivalent`, the equivalence relation "differ by a principal divisor";
* `OrderSystem.ClassGroup`, the divisor class group `WeilDivisor X ⧸ principal`, with its
  quotient map `OrderSystem.divisorClass` and the characterization of equal classes;
* `OrderSystem.weightedDegreeClass` and `OrderSystem.picZero`: when principal divisors have
  weighted degree zero (the geometric fact that a rational function has as many zeros as poles,
  counted with residue-field degrees on a curve over a non-algebraically-closed field, recorded
  here as the hypothesis `IsWeightedDegreeZero`), the weighted degree descends to the class
  group, and `Pic⁰` is the kernel of that descended weighted degree.

The abstract `Pic⁰` is the kernel of the degree, with the geometric degree supplied as a weight.
This file builds only the divisor-class side `Cl(X)` of the comparison `Cl(X) ≅ Pic X`: the Picard
group and the equivalence to it are not constructed here. Nor are the geometric `ord_x`
(residue-field valuations of a function field) and the proof that a principal divisor has weighted
degree zero; both are abstracted to the data of an `OrderSystem`, a weight function, and the
predicate `IsWeightedDegreeZero`.

No external mathematics is vendored. This reuses Tau Ceti's `WeilDivisor` API and Mathlib's
`Finsupp.ofSupportFinite` (to assemble a finitely supported function from coordinatewise data) and
`QuotientAddGroup` quotient machinery.
-/

public section

namespace TauCeti

namespace AlgebraicGeometry

namespace WeilDivisor

/-- An *order system* on a type of points `X` with values in a group `G`: a family of
`ℤ`-valued homomorphisms `ord x : G →+ ℤ`, the orders of vanishing at each point, such that
every `g : G` vanishes to nonzero order at only finitely many points.

Instantiate `G` with `Additive Kˣ` for the multiplicative group of a function field `K`: then
`ord x` is the order of vanishing `ord_x(f)` of a rational function at the point `x`, and the
finiteness condition records that a rational function has zeros and poles at only finitely many
points. The principal divisor of `f` is `Σ_x ord_x(f) · [x]`. -/
structure OrderSystem (X G : Type*) [AddCommGroup G] where
  /-- The order of vanishing at each point, as a homomorphism `G →+ ℤ`. -/
  ord : X → G →+ ℤ
  /-- Each group element has nonzero order at only finitely many points. -/
  finite_support : ∀ g, (Function.support fun x => ord x g).Finite

namespace OrderSystem

variable {X G : Type*} [AddCommGroup G] (S : OrderSystem X G)

/-- The principal divisor `Σ_x ord_x(g) · [x]` attached to `g : G`. -/
noncomputable def principalDivisor (g : G) : WeilDivisor X :=
  Finsupp.ofSupportFinite (fun x => S.ord x g) (S.finite_support g)

@[simp]
lemma coeff_principalDivisor (g : G) (x : X) :
    coeff (S.principalDivisor g) x = S.ord x g := by
  rw [principalDivisor, coeff, Finsupp.ofSupportFinite_coe]

/-- Principal divisors as a homomorphism `G →+ WeilDivisor X`. -/
noncomputable def principalHom : G →+ WeilDivisor X where
  toFun := S.principalDivisor
  map_zero' := by ext x; simp
  map_add' g₁ g₂ := by ext x; simp

@[simp]
lemma principalHom_apply (g : G) : S.principalHom g = S.principalDivisor g := by
  rw [principalHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]

/-- The subgroup of principal divisors. -/
noncomputable def principalSubgroup : AddSubgroup (WeilDivisor X) :=
  S.principalHom.range

lemma mem_principalSubgroup {D : WeilDivisor X} :
    D ∈ S.principalSubgroup ↔ ∃ g, S.principalDivisor g = D :=
  AddMonoidHom.mem_range

/-- The subgroup of principal divisors is the range of the principal-divisor homomorphism. -/
lemma principalSubgroup_eq_range : S.principalSubgroup = S.principalHom.range := by
  ext D
  rw [mem_principalSubgroup, AddMonoidHom.mem_range]
  simp only [principalHom_apply]

@[simp]
lemma principalDivisor_mem_principalSubgroup (g : G) :
    S.principalDivisor g ∈ S.principalSubgroup :=
  ⟨g, rfl⟩

variable {S}

variable (S)

/-- The *divisor class group* `Cl(X) = WeilDivisor X ⧸ (principal divisors)` of an order
system `S`. -/
abbrev ClassGroup : Type _ :=
  WeilDivisor X ⧸ S.principalSubgroup

/-- The divisor class of a Weil divisor in the divisor class group. -/
noncomputable def divisorClass : WeilDivisor X →+ S.ClassGroup :=
  QuotientAddGroup.mk' S.principalSubgroup

/-- The divisor-class map is the canonical additive quotient projection
`WeilDivisor X → Cl(X)`. This is the definitional equation, exposed so that downstream files can
rewrite between `divisorClass` and `QuotientAddGroup.mk'`. -/
lemma divisorClass_eq_mk' (D : WeilDivisor X) :
    S.divisorClass D = QuotientAddGroup.mk' S.principalSubgroup D := by
  unfold OrderSystem.divisorClass
  rfl

lemma divisorClass_surjective : Function.Surjective S.divisorClass :=
  QuotientAddGroup.mk'_surjective S.principalSubgroup

@[simp]
lemma divisorClass_principalDivisor (g : G) :
    S.divisorClass (S.principalDivisor g) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (S.principalDivisor_mem_principalSubgroup g)

lemma divisorClass_eq_zero_iff {D : WeilDivisor X} :
    S.divisorClass D = 0 ↔ D ∈ S.principalSubgroup :=
  QuotientAddGroup.eq_zero_iff D

/-- The universal property of the divisor class group: a homomorphism `φ : WeilDivisor X →+ H`
that sends every principal divisor to `0` descends to a homomorphism `Cl(X) →+ H`. -/
noncomputable def ClassGroup.lift {H : Type*} [AddCommGroup H] (φ : WeilDivisor X →+ H)
    (hφ : ∀ g, φ (S.principalDivisor g) = 0) : S.ClassGroup →+ H :=
  QuotientAddGroup.lift S.principalSubgroup φ (by
    rintro _ ⟨g, rfl⟩
    rw [AddMonoidHom.mem_ker]
    exact hφ g)

@[simp]
lemma ClassGroup.lift_divisorClass {H : Type*} [AddCommGroup H] (φ : WeilDivisor X →+ H)
    (hφ : ∀ g, φ (S.principalDivisor g) = 0) (D : WeilDivisor X) :
    ClassGroup.lift S φ hφ (S.divisorClass D) = φ D :=
  QuotientAddGroup.lift_mk' S.principalSubgroup _ D

/-- An order system has *weighted-degree-zero principal divisors* for a weight `w : X → ℤ` when
every principal divisor has weighted degree zero.

For a smooth proper curve over a field `k`, the intended weight is the residue-field degree
`x ↦ [κ(x) : k]`; this is the geometric fact that a rational function has as many zeros as
poles, counted with residue-field degrees. -/
@[expose] def IsWeightedDegreeZero (w : X → ℤ) : Prop :=
  ∀ g, weightedDegree w (S.principalDivisor g) = 0

variable {S}

lemma IsWeightedDegreeZero.principalSubgroup_le_weightedDegree_ker {w : X → ℤ}
    (h : S.IsWeightedDegreeZero w) :
    S.principalSubgroup ≤ (weightedDegree w : WeilDivisor X →+ ℤ).ker := by
  rintro D ⟨g, rfl⟩
  rw [AddMonoidHom.mem_ker]
  exact h g

/-- When principal divisors have weighted degree zero, the weighted degree map descends to the
divisor class group: linearly equivalent divisors have the same weighted degree. -/
noncomputable def weightedDegreeClass (w : X → ℤ) (h : S.IsWeightedDegreeZero w) :
    S.ClassGroup →+ ℤ :=
  QuotientAddGroup.lift S.principalSubgroup (weightedDegree w)
    h.principalSubgroup_le_weightedDegree_ker

@[simp]
lemma weightedDegreeClass_divisorClass (w : X → ℤ) (h : S.IsWeightedDegreeZero w)
    (D : WeilDivisor X) :
    weightedDegreeClass w h (S.divisorClass D) = weightedDegree w D :=
  QuotientAddGroup.lift_mk' S.principalSubgroup h.principalSubgroup_le_weightedDegree_ker D

/-- The weighted-degree-zero part of the divisor class group, the abstract `Pic⁰`: the kernel of the
weighted degree map on divisor classes. -/
@[expose] noncomputable def picZero (w : X → ℤ) (h : S.IsWeightedDegreeZero w) :
    AddSubgroup S.ClassGroup :=
  (weightedDegreeClass w h).ker

lemma mem_picZero (w : X → ℤ) (h : S.IsWeightedDegreeZero w) {c : S.ClassGroup} :
    c ∈ picZero w h ↔ weightedDegreeClass w h c = 0 :=
  AddMonoidHom.mem_ker

/-- The class of a Weil divisor lies in `picZero` exactly when that representative has weighted
degree zero; the value is well defined because the weighted degree descends to the class. -/
@[simp]
lemma divisorClass_mem_picZero (w : X → ℤ) (h : S.IsWeightedDegreeZero w) {D : WeilDivisor X} :
    S.divisorClass D ∈ picZero w h ↔ weightedDegree w D = 0 := by
  rw [mem_picZero, weightedDegreeClass_divisorClass]

end OrderSystem

end WeilDivisor

end AlgebraicGeometry

end TauCeti
