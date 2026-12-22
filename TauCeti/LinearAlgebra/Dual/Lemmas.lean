/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Span.Defs
import TauCeti.RingTheory.Ideal.Operations
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
A functional `f` with `f x = 1` splits a module into the line through `x` and the kernel of `f`.
This file records the projection `id - f(·) • x` that this splitting defines, the factorization
of `r • id` through `f` when `r` annihilates `ker f`, and the dimension count for the trace of
`ker f` on a subspace on which `f` does not vanish. A basis `X` with `f (X j) ≠ 0` yields a basis
of `ker f` by moving each other `X i` into `ker f` along `X j`.
A codimension-one subspace, even in an infinite-dimensional ambient space, is the kernel
of a nonzero functional. Since functionals separate points, a vector space whose endomorphism
algebra is finite-dimensional is itself finite-dimensional. In a projective module over any
semiring, functionals also detect membership in `I • M` for a two-sided ideal `I`.
Over a field, a linearly independent family of vectors has a biorthogonal family of functionals,
and on a finite-dimensional space a linearly independent family of functionals has a biorthogonal
family of vectors. Finitely many linearly independent functionals take independent values on any
vector space. Over any ring, a finite biorthogonal family of vectors `v` and linear forms `f`
splits the module as the span of the `v j` plus the common kernel of the `f i`. Linearly
independent functionals, as many as the dimension, span the dual space
and so separate points. Conversely, a separating family of functionals on a finite-dimensional
space contains such a family, which gives coordinates on the space.

* `Module.Dual.ker_id_sub_smulRight`: if `f x = 1`, the kernel of `id - f(·) • x` is the line
  through `x`.
* `Module.Dual.smulRight_smul_eq_smul_id`: if `f x = 1` and `r` annihilates `ker f`, then
  `r • id` factors through `f` as `y ↦ (r • f) y • x`.
* `Module.Dual.linearIndependent_iff_apply_basis`: a family of forms is linearly independent
  exactly when the family of its coefficient vectors with respect to a basis is.
* `Module.Dual.eval_eq_applyₗ`: evaluation into the double dual is `LinearMap.applyₗ`.
* `Module.Dual.linearIndependent_proj` and `Module.Dual.span_range_proj_eq_top`: the coordinate
  projections on `ι → R` are linearly independent in the dual space, and span it when `ι` is
  finite.
* `Module.Dual.apply_eq_mul_apply_of_nonneg`: over an ordered ring, if `f x = 1`, a functional `g`
  nonnegative on the half-space `{v | 0 ≤ f v}` is the multiple `g x • f` of `f`.
* `Module.Dual.finrank_ker_inf_add_one`: if `f` does not vanish on a finite-dimensional subspace
  `U`, then `ker f ⊓ U` has codimension one in `U`. This is the relative form of Mathlib's
  `Module.Dual.finrank_ker_add_one_of_ne_zero`.
* `Module.Dual.finrank_quotient_ker_eq_one_of_ne_zero`: the kernel of a nonzero functional has
  codimension one.
* `Module.Dual.apply_smul_eq_apply_smul_of_finrank_eq_one`: any two functionals on a line are
  proportional, `c w • ψ = ψ w • c`.
* `Module.Dual.smul_evalEquiv_symm_dualMap`: on a line `L`, the vector whose pairings are
  `ψ ↦ β (C.symm ψ)` for `C : P ≃ L^*` is `β p / C p w` times `w`, in the multiplied-out form
  `C p w • x = β p • w`.
* `Module.Dual.linearIndependent_sub_div_smul` and `Module.Dual.span_sub_div_smul_eq_ker`: if
  `X` is a basis and `f (X j) ≠ 0`, the vectors `X i - (f (X i) / f (X j)) • X j`, `i ≠ j`, form a
  basis of `ker f`.
* `Module.Dual.span_sup_inf_ker_ne_top`: if `ker φ₁ ≠ ker φ₂` both avoid `p`, then
  `span K {p} ⊔ (ker φ₁ ⊓ ker φ₂) ≠ ⊤`.
* `TauCeti.exists_forall_pos_and_forall_notMem`: find a point preserving finitely many strict
  linear inequalities while avoiding finitely many proper submodules.
* `Module.Dual.span_range_comp_eq_top_of_injective`: pulling a spanning family of forms back along
  an injective linear map still spans the dual.
* `Submodule.exists_dual_ker_eq_of_finrank_quotient_eq_one`: every codimension-one subspace
  is the kernel of a nonzero functional.
* `Submodule.exists_dual_apply_eq_one_of_ne_top`: if a subspace `p` is not everything, some
  functional vanishes on `p` and equals one at some vector.
* `Submodule.isCompl_span_range_iInf_ker_of_apply_eq_ite`: a finite biorthogonal family of vectors
  `v` and linear forms `f` splits the module as `span (range v) ⊕ ⋂ᵢ ker (f i)`.
* `Module.forall_dual_apply_mem_iff`: in a projective module, `m ∈ I • M` for a two-sided ideal
  `I` exactly when every linear functional takes a value in `I` at `m`.
* `Module.Finite.of_finite_end`: a vector space is finite-dimensional once its endomorphism
  algebra is, and `Module.Finite.of_surjective_end`: in particular once a finite-dimensional space
  maps linearly onto its endomorphism algebra.
* `LinearMap.finrank_range_flip`: a pairing `B : V₁ →ₗ[K] V₂ →ₗ[K] K` with `V₂` reflexive and
  its transpose `B.flip` have the same rank.
* `LinearIndependent.exists_dual_forall_apply_eq_ite`: a linearly independent family of vectors
  has a biorthogonal family of functionals, `f i (v j) = if i = j then 1 else 0`.
* `LinearIndependent.exists_forall_apply_eq_ite_of_dual`: on a finite-dimensional space, a linearly
  independent family of functionals has a biorthogonal family of vectors.
* `LinearIndependent.pi_surjective`: finitely many linearly independent functionals assemble into
  a surjective map `LinearMap.pi l`, on any vector space.
* `LinearIndependent.eq_zero_of_forall_apply_eq_zero`: linearly independent functionals, as many
  as the dimension, have no common zero but `0`.
* `LinearIndependent.exists_sum_smul_eq_proj`, `LinearIndependent.pi_bijective`,
  `LinearIndependent.det_pi_ne_zero`: `#ι` linearly independent forms on `Kⁱ` express every
  coordinate projection and assemble into a bijective endomorphism of nonzero determinant.
* `Module.Dual.span_range_proj` and `LinearIndependent.exists_linearIndependent_sumElim_proj`: the
  coordinate forms span the dual of `Rⁱ`, so over a field a linearly independent family of forms
  extends by coordinate forms to a basis of the dual.
* `Module.Dual.exists_ne_zero_apply_nonpos`: in a module of rank greater than one over a linearly
  ordered division ring, any two linear functionals are both nonpositive at some nonzero vector.
* `Module.Dual.exists_bijective_pi_of_iInf_ker_eq_bot`: on a finite-dimensional space, a family
  of functionals with no common zero but `0` contains `finrank K V` members that form coordinates.
* `Matrix.of_apply_eq_mul_transpose_toMatrix'_pi` and `Matrix.det_of_apply_eq_det_mul_det_pi`:
  evaluating linear forms `l` on `ι → R` against vectors `x` multiplies `Matrix.of x` on the right
  by `(LinearMap.toMatrix' (LinearMap.pi l))ᵀ`, so for `#ι` forms and `#ι` vectors its determinant
  is `(Matrix.of x).det * LinearMap.det (LinearMap.pi l)`.
-/

public section

namespace Module.Dual

open Module

section Semiring

variable {K V : Type*} [Semiring K] [AddCommGroup V] [Module K V]

/-- If `f x = 1`, the kernel of `id - f(·) • x` is the line through `x`. -/
@[simp]
theorem ker_id_sub_smulRight (f : Dual K V) {x : V} (hfx : f x = 1) :
    LinearMap.ker (LinearMap.id - LinearMap.smulRight f x) = K ∙ x := by
  ext y
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, sub_eq_zero, Submodule.mem_span_singleton]
  exact ⟨fun h => ⟨f y, h.symm⟩, by rintro ⟨c, rfl⟩; simp [hfx]⟩

end Semiring

section CommRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

end CommRing

section CommSemiring

section Basis

variable {R M ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

end Basis

section Proj

variable (R ι : Type*) [CommSemiring R]

end Proj

end CommSemiring

section OrderedCommRing

variable {R V : Type*} [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R] [AddCommGroup V]
  [Module R V]

end OrderedCommRing

section DivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- If a functional `f` does not vanish on a finite-dimensional subspace `U`, then `ker f ⊓ U` has
codimension one in `U`. -/
theorem finrank_ker_inf_add_one {f : Dual K V} {U : Submodule K V} [FiniteDimensional K U]
    (hU : ¬ U ≤ LinearMap.ker f) :
    finrank K ↥(LinearMap.ker f ⊓ U) + 1 = finrank K U := by
  have hne : f.domRestrict U ≠ 0 := fun h => hU fun x hx => by
    simpa using LinearMap.congr_fun h ⟨x, hx⟩
  have hker : LinearMap.ker (f.domRestrict U) = (LinearMap.ker f ⊓ U).comap U.subtype := by
    rw [LinearMap.ker_domRestrict, Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq]
  have hfin := finrank_ker_add_one_of_ne_zero hne
  rwa [hker, (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq] at hfin

end DivisionRing

section Field

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

end Field

end Module.Dual

namespace TauCeti

section OrderedField

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

end OrderedField

end TauCeti

namespace Submodule

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

end Submodule

namespace Module

end Module

namespace Module.Finite

end Module.Finite

namespace LinearMap

variable {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
  [Module K V₂] [Module.IsReflexive K V₂]

end LinearMap

namespace LinearIndependent

open Module

section Biorthogonal

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]

end Biorthogonal

section Separation

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype ι]

end Separation

end LinearIndependent

namespace Module.Dual

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

end Module.Dual

namespace Matrix

end Matrix
