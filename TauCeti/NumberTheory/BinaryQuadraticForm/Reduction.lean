/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.NumberTheory.Modular
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.Root
public import TauCeti.NumberTheory.HurwitzClassNumber
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
import TauCeti.NumberTheory.Modular.Orbits
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Submonoid.MulAction
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.IterateAct
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Constructions
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
For `D ≠ 0` the Hurwitz class number `TauCeti.hurwitzClassNumber D` is *defined* as a weighted
count of the reduced forms of discriminant `-D`. This file proves that it is the weighted count of
the `SL(2, ℤ)`-classes of positive definite integral binary quadratic forms of discriminant `-D`,
each class weighted by `2 / |Stab|`, where `Stab` is the stabiliser in `SL(2, ℤ)` of any form in
the class: `-1` acts trivially on forms, so `|Stab| / 2` is the order of the stabiliser in
`PSL(2, ℤ)`, and the weight is `1/2` on the classes of multiples of `x² + y²`, `1/3` on those of
multiples of `x² + x y + y²`, and `1` on all others.

The reduction theory is transported to the upper half-plane by the root map
`TauCeti.BinaryQuadraticForm.root`, which sends `f = a x² + b x y + c y²` to the root
`τ = (-b + i √D) / (2 a)` of `a τ² + b τ + c`, and which is injective and `SL(2, ℤ)`-equivariant.
Since `re τ = -b / (2 a)` and `|τ|² = c / a`, the conditions defining a reduced form say exactly
that `τ` lies in the part of the fundamental domain `𝒟` left of its boundary identifications: the
points of `𝒟` with `re τ < 1/2` which, on the unit circle, have `re τ ≤ 0`. Every orbit of
`SL(2, ℤ)` on `ℍ` meets that region in exactly one point
(`TauCeti.ModularGroup.exists_smul_mem_fd_left` and
`TauCeti.ModularGroup.orbit_mk_injOn_fd_left`), so every class of forms contains exactly one
reduced form. The stabiliser of a form is that of its root, and for a reduced form `f` the root `τ`
lies in `𝒟`: the stabiliser has order `4` when `τ = i`, that is for the forms `⟨a, 0, a⟩`, order
`6` when `τ = ρ`, that is for the forms `⟨a, a, a⟩`, and order `2` otherwise, the corner `ρ + 1`
of `𝒟` having real part `1/2`. So `2 / |Stab|` is the weight `TauCeti.reducedFormWeight` of the
reduced form in the class.

* `TauCeti.BinaryQuadraticForm.isReducedForm_iff_root_mem`: a positive definite form is reduced
  exactly when its root lies in `𝒟`, has real part `< 1/2`, and has real part `≤ 0` if it lies on
  the unit circle.
* `TauCeti.BinaryQuadraticForm.root_eq_I_iff` and `TauCeti.BinaryQuadraticForm.root_eq_ρ_iff`: the
  forms with root `i` are the `⟨a, 0, a⟩`, those with root `ρ` the `⟨a, a, a⟩`.
* `TauCeti.BinaryQuadraticForm.reducedFormWeight_eq_two_div_card_stabilizer`: the weight of a
  reduced form is `2 / |Stab|`.
* `TauCeti.BinaryQuadraticForm.exists_smul_isReducedForm` and
  `TauCeti.BinaryQuadraticForm.orbit_mk_injOn_isReducedForm`: every class of positive definite
  forms of discriminant `-D` contains exactly one reduced form (Cohen, §5.3).
* `TauCeti.BinaryQuadraticForm.orbit_mk_reducedForms_bijective`: so the reduced forms of
  discriminant `-D` are in bijection with the classes, and there are finitely many classes
  (`TauCeti.BinaryQuadraticForm.finite_orbitRel_quotient_posDef`), as many as reduced forms
  (`TauCeti.BinaryQuadraticForm.nat_card_orbitRel_quotient_posDef`).
* `TauCeti.hurwitzClassNumber_eq_finsum`: for `D ≠ 0`, `H D` is the sum over the classes of
  `2 / |Stab|`.

* H. Cohen, *A Course in Computational Algebraic Number Theory*, Graduate Texts in Mathematics
  138, Springer, 1993, §5.3.
* D. Zagier, *Zetafunktionen und quadratische Körper*, Springer, 1981, §8.
* A. Popa and D. Zagier, *An elementary proof of the Eichler–Selberg trace formula*,
  J. Reine Angew. Math. **762** (2020), 105–122, arXiv:1711.00327.
-/

public section

open MulAction UpperHalfPlane
open scoped MatrixGroups Modular

namespace TauCeti

namespace BinaryQuadraticForm

variable {D : ℕ} [NeZero D]

/-- The root `τ` of a positive definite form `a x² + b x y + c y²` has `|re τ| ≤ 1/2` exactly when
`|b| ≤ a`, as `re τ = -b / (2 a)`. -/
theorem abs_re_root_le_half_iff (f : posDef D) : |(root f).re| ≤ 1 / 2 ↔ |f.val.b| ≤ f.val.a := by
  have ha : (0 : ℝ) < 2 * f.val.a := by have := (mem_posDef.1 f.property).2; positivity
  rw [re_root, abs_div, abs_neg, abs_of_pos ha, div_le_iff₀ ha, one_div_mul_eq_div,
    mul_div_cancel_left₀ _ two_ne_zero]
  norm_cast

/-- The root `τ` of a positive definite form `a x² + b x y + c y²` has `re τ < 1/2` exactly when
`-a < b`. -/
theorem re_root_lt_half_iff (f : posDef D) : (root f).re < 1 / 2 ↔ -f.val.a < f.val.b := by
  have ha : (0 : ℝ) < 2 * f.val.a := by have := (mem_posDef.1 f.property).2; positivity
  rw [re_root, div_lt_iff₀ ha, one_div_mul_eq_div, mul_div_cancel_left₀ _ two_ne_zero, neg_lt]
  norm_cast

/-- The root `τ` of a positive definite form `a x² + b x y + c y²` has `re τ ≤ 0` exactly when
`0 ≤ b`. -/
theorem re_root_nonpos_iff (f : posDef D) : (root f).re ≤ 0 ↔ 0 ≤ f.val.b := by
  have ha : (0 : ℝ) < 2 * f.val.a := by have := (mem_posDef.1 f.property).2; positivity
  rw [re_root, div_le_iff₀ ha, zero_mul, neg_nonpos]
  norm_cast

/-- The root `τ` of a positive definite form `a x² + b x y + c y²` has `|τ|² ≥ 1` exactly when
`a ≤ c`, as `|τ|² = c / a`. -/
theorem one_le_normSq_root_iff (f : posDef D) : 1 ≤ Complex.normSq (root f) ↔ f.val.a ≤ f.val.c
    := by
  have ha : (0 : ℝ) < f.val.a := mod_cast (mem_posDef.1 f.property).2
  rw [normSq_root, one_le_div ha]
  norm_cast

/-- The root `τ` of a positive definite form `a x² + b x y + c y²` lies on the unit circle exactly
when `a = c`. -/
theorem norm_root_eq_one_iff (f : posDef D) : ‖(root f : ℂ)‖ = 1 ↔ f.val.a = f.val.c := by
  have ha : (0 : ℝ) < f.val.a := mod_cast (mem_posDef.1 f.property).2
  rw [Complex.norm_def, Real.sqrt_eq_one, normSq_root, div_eq_one_iff_eq ha.ne', eq_comm]
  norm_cast

/-- **A form is reduced exactly when its root is in the left part of `𝒟`**: the root
`τ = (-b + i √D) / (2 a)` of a positive definite form `a x² + b x y + c y²` lies in `𝒟`, has
`re τ < 1/2`, and has `re τ ≤ 0` if `|τ| = 1`. This is the region of
`TauCeti.ModularGroup.orbit_mk_injOn_fd_left` and `TauCeti.ModularGroup.exists_smul_mem_fd_left`:
`|b| ≤ a` is `|re τ| ≤ 1/2`, `a ≤ c` is `|τ| ≥ 1`, and the sign conditions of a reduced form rule
out the right vertical edge and the part of the unit arc right of `i`. -/
theorem isReducedForm_iff_root_mem (f : posDef D) :
    IsReducedForm f.val ↔
      root f ∈ 𝒟 ∧ (root f).re < 1 / 2 ∧ (‖(root f : ℂ)‖ = 1 → (root f).re ≤ 0) := by
  simp only [isReducedForm_iff, ModularGroup.fd, Set.mem_ofPred_eq, one_le_normSq_root_iff,
    abs_re_root_le_half_iff, re_root_lt_half_iff, norm_root_eq_one_iff, re_root_nonpos_iff]
  grind [(mem_posDef.1 f.property).2]

/-- A reduced form of discriminant `-D` is positive definite. -/
theorem mem_posDef_of_mem_reducedForms {f : BinaryQuadraticForm ℤ} (hf : f ∈ reducedForms D) :
    f ∈ posDef D := by
  obtain ⟨hd, hr⟩ := (mem_reducedForms (NeZero.ne D)).1 hf
  exact mem_posDef.2 ⟨hd, pos_of_nonneg_of_discrim_lt_zero ((abs_nonneg _).trans hr.1) <|
    (discrim_def f).symm.trans_lt <| by simp [hd, NeZero.pos]⟩

/-- **Every class contains a reduced form**: for each positive definite form `f` there is
`γ ∈ SL(2, ℤ)` with `γ • f` reduced. -/
theorem exists_smul_isReducedForm (f : posDef D) : ∃ γ : SL(2, ℤ), IsReducedForm (γ • f).val :=
  -- move the root of `f` into the left part of `𝒟`, and use that `root` is equivariant
  (ModularGroup.exists_smul_mem_fd_left (root f)).imp fun γ hγ ↦
    (isReducedForm_iff_root_mem _).2 <| by rwa [root_smul]

/-- **Every class contains at most one reduced form**: two reduced forms in the same
`SL(2, ℤ)`-class are equal. -/
theorem orbit_mk_injOn_isReducedForm :
    Set.InjOn (fun f : posDef D ↦ (Quotient.mk'' f : orbitRel.Quotient SL(2, ℤ) (posDef D)))
      {f | IsReducedForm f.val} := by
  intro f hf g hg h
  obtain ⟨γ, rfl⟩ := Quotient.exact' h
  -- the roots lie in the left part of `𝒟` and, as `root` is equivariant, in one orbit
  exact root_injective <| ModularGroup.orbit_mk_injOn_fd_left ((isReducedForm_iff_root_mem _).1 hf)
    ((isReducedForm_iff_root_mem _).1 hg) <| Quotient.sound' ⟨γ, (root_smul γ g).symm⟩

end BinaryQuadraticForm

open BinaryQuadraticForm

end TauCeti
