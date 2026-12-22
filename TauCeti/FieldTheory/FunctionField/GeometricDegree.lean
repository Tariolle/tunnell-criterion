/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Minpoly.IsIntegrallyClosedIn
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
import Mathlib.FieldTheory.Separable
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
Let `F' / k'` be a finite extension of an algebraic function field `F / k`, so that `k'` is the
constant field upstairs and `k` the constant field downstairs.  The two degrees `[F' : F]` and
`[k' : k]` are related through the **compositum** `F · k'`, formed inside `F'`: the tower
`F ⊆ F·k' ⊆ F'` splits `[F' : F]` as `[F·k' : F] · [F' : F·k']`, and the second factor is the
**geometric degree** `n(F'/F)`, the degree of the extension after the constants have been
absorbed.

When `F` and `k'` are linearly disjoint over `k` this reads `[F' : F] = n(F'/F) · [k' : k]`.  The
hypothesis is carried here in the degree form `[F·k' : F] = [k' : k]`; that equality is equivalent
to linear disjointness when `k' / k` is finite and `k` sits in both `F` and `k'` compatibly with
the two routes into `F'`, and without those provisos it can hold for want of content, both sides
being `0`.  In particular `[k' : k]` divides `[F' : F]`, which is what turns the cross-multiplied
degree identity `[k' : k] · deg (Con D) = [F' : F] · deg D` for the conorm into
`deg (Con D) = n(F'/F) · deg D`.

Linear disjointness is not automatic; it is what an inseparable constant field extension can
destroy.  It does hold whenever `k' / k` is separable and `k` is the exact constant field of `F`;
that is `TauCeti.linearDisjoint_fieldRange_of_isIntegrallyClosedIn`, from which the degree
equality is derived here.
Mathlib's predicate `IntermediateField.LinearDisjoint` also supplies the degree equality, through
`TauCeti.finrank_constantCompositum_eq_finrank_of_linearDisjoint`.

The name is justified by extending the constants: if `k'` is relatively algebraically closed in
`F'` and `K / k'` is separable algebraic, for instance an algebraic closure of a perfect `k'`, then
the degree of `F' · K` over `F · K` is again `n(F'/F)`. Over a perfect `k`, with `K` an algebraic
closure of `k`, this is Stichtenoth's splitting `[F' : F] = [F' · K : F · K] · [k' : k]`.

* `TauCeti.constantCompositum`: the compositum `F · k'` inside `F'`.
* `TauCeti.geometricDegree`: the geometric degree `n(F'/F) = [F' : F·k']`.
* `TauCeti.constantCompositumAlgebra`: the `k'`-algebra structure on `F · k'`, with the scalar
  towers `TauCeti.isScalarTower_constantCompositum` and
  `TauCeti.isScalarTower_base_constantCompositum`.

* `TauCeti.constantCompositum_toSubfield_eq_adjoin_toSubfield`: adjoining constants to a
  field gives the same subfield as adjoining its image to the constants.
* `TauCeti.constantCompositum_adjoin_simple_toSubfield`: extending the constants of `k(t)`
  gives `K(t)` as a subfield of the ambient field.
* `TauCeti.constantCompositum_eq_top_iff`: an intermediate field into which `k'` maps is generated
  over `F` by the image of `k'` exactly when it is the compositum `F · k'`.
* `TauCeti.constantCompositum_eq_top_iff_of_range_eq`: the compositum `F · k'` depends only on
  the image of `F` in `F'`.
* `TauCeti.constantCompositum_eq_top_of_eq_top`: if `F' = F · k'`, then `F' = E · k'` for every
  intermediate field `E` of `F' / F`.
* `TauCeti.constantCompositum_tower_eq_top`: if `F' = F · k'` and `F'' = F' · k''` in a compatible
  square of extensions, then `F'' = F · k''`.
* `TauCeti.constantCompositum_eq_top_iff_adjoin_range_eq_top`: `F'` is the compositum `F · k'`
  exactly when the image of `F` generates `F'` over `k'`.
* `TauCeti.constantCompositum_eq_top_of_span_eq_top`: `F'` is the compositum `F · k'` when the
  image of `F` spans `F'` linearly over `k'`.
* `TauCeti.finrank_constantCompositum_mul_geometricDegree`: the tower law
  `[F·k' : F] · n(F'/F) = [F' : F]`.
* `TauCeti.finrank_eq_geometricDegree_mul_finrank_of_finrank_constantCompositum_eq`:
  `[F' : F] = n(F'/F) · [k' : k]` when adjoining the constants to `F` costs `[k' : k]`, and
  `TauCeti.finrank_dvd_finrank_of_finrank_constantCompositum_eq` for the divisibility it contains.
* `TauCeti.geometricDegree_eq_finrank_of_constantCompositum_eq_bot`: the geometric degree is
  the whole degree as soon as the compositum is trivial, however that is established.
* `TauCeti.geometricDegree_eq_finrank`: the geometric degree is the whole degree when the
  constants of `F'` already lie in `F`.
* `TauCeti.geometricDegree_eq_one_iff`: the geometric degree is one exactly when `F'` is the
  compositum `F · k'`.
* `TauCeti.finrank_constantCompositum_eq_finrank_of_isSeparable`: that degree equality holds for a
  separable constant field extension over an exact constant field.
* `TauCeti.linearDisjoint_fieldRange_of_isIntegrallyClosedIn` and
  `TauCeti.linearIndependent_algebraMap_comp_of_isIntegrallyClosedIn`: the stronger
  linear-disjointness and persistence-of-linear-independence statements from which that degree
  equality follows.
* `TauCeti.finrank_constantCompositum_eq_finrank_of_linearDisjoint`: it also follows from
  `IntermediateField.LinearDisjoint`, under which `F · M' ≤ F · M` forces `M' ≤ M` for
  subextensions `M`, `M'` of `k' / k`
  (`TauCeti.le_of_constantCompositum_le_of_linearDisjoint`).
* `TauCeti.geometricDegree_eq_relfinrank_adjoin`: the geometric degree is the degree
  `[F' · K : F · K]` after a separable algebraic constant field extension `K / k'`.
* `TauCeti.finrank_eq_relfinrank_adjoin_mul_finrank`: `[F' : F] = [F' · K : F · K] · [k' : k]`
  (Stichtenoth, Proposition 3.6.6).

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.6: the degree form `[F·k' : F] = [k' : k]` extracted from Proposition 3.6.1(b) (whose
  own statement, the persistence over `k'` of linear independence over `k`, is
  `TauCeti.linearIndependent_algebraMap_comp_of_isIntegrallyClosedIn`) is
  `TauCeti.finrank_constantCompositum_eq_finrank_of_isSeparable`, the geometric degree
  `[F' : F·k']` is the factor appearing in Corollary 3.6.4, the splitting
  `[F' : F] = n(F'/F) · [k' : k]` is the companion of Proposition 3.6.6, and
  `TauCeti.finrank_eq_relfinrank_adjoin_mul_finrank` is Proposition 3.6.6 itself.  Section III.1
  (Corollary 3.1.14) is the cross-multiplied conorm identity this feeds, in
  `TauCeti.FieldTheory.FunctionField.Divisor.Conorm`.

-/

public section

open IntermediateField

namespace TauCeti

universe u u' v v'

variable {k : Type u} {F : Type v} {k' : Type u'} {F' : Type v'}
variable [Field F] [Field F']

section Compositum

variable [CommSemiring k'] [Algebra k' F'] [Algebra F F'] (F k' F')

/-- The **compositum** `F · k'` formed inside `F'`: the smallest intermediate field of `F' / F`
containing the image of the commutative semiring `k'` under `algebraMap k' F'`.

In the intended application `k'` is the constant field of the upper function field `F' / k'` and
`F / k` is the lower function field, so `F · k'` is `F` with the constants of `F'` adjoined. -/
def constantCompositum : IntermediateField F F' :=
  IntermediateField.adjoin F (Set.range (algebraMap k' F'))

/-- The image of every element of `k'` lies in the compositum `F · k'`. -/
@[simp]
theorem algebraMap_mem_constantCompositum (c : k') :
    algebraMap k' F' c ∈ constantCompositum F k' F' :=
  IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩

/-
Proved by `(rfl)`, not `rfl`: the body of `constantCompositum` is not `@[expose]`d, so the equation
is definitional only inside this module, and downstream consumers need this lemma to connect the
compositum to `IntermediateField.adjoin`.
-/
/-- The defining equation of the compositum `F · k'`: it is `F` with the image of `k'` in `F'`
adjoined. -/
theorem constantCompositum_def :
    constantCompositum F k' F' = IntermediateField.adjoin F (Set.range (algebraMap k' F')) :=
  (rfl)

/-- The universal property of the compositum `F · k'`: it is the least intermediate field of
`F' / F` containing the image of `k'`. -/
@[simp]
theorem constantCompositum_le_iff {K : IntermediateField F F'} :
    constantCompositum F k' F' ≤ K ↔ ∀ c : k', algebraMap k' F' c ∈ K := by
  simp [constantCompositum_def, IntermediateField.adjoin_le_iff, Set.range_subset_iff]

/-- The `k'`-algebra structure on the compositum `F · k'` formed inside `F'`, through which `k'`
maps into `F · k'`. It is not an instance: `F · k'` may carry another `k'`-algebra structure, for
instance one through `F` when `k'` is the original constant field. -/
abbrev constantCompositumAlgebra : Algebra k' (constantCompositum F k' F') :=
  ((algebraMap k' F').codRestrict _ (algebraMap_mem_constantCompositum F k' F')).toAlgebra

/-- The **geometric degree** `n(F'/F)`: the degree `[F' : F·k']` of `F'` over the compositum
`F · k'`, that is, what remains of `F' / F` once the image of `k'` has been adjoined to `F`.

In the intended application `F' / k'` is a finite extension of the function field `F / k` with
constant field `k'` upstairs, and `n(F'/F)` is the degree of the extension after the constants
have been absorbed.  Under linear disjointness of `F` and `k'` over `k` it is the quotient
`[F' : F] / [k' : k]`; see
`TauCeti.finrank_eq_geometricDegree_mul_finrank_of_finrank_constantCompositum_eq`.  It is the
factor `[F' : F·k']` by which the conorm multiplies degrees in Stichtenoth's Corollary 3.6.4. -/
noncomputable def geometricDegree : ℕ :=
  Module.finrank (constantCompositum F k' F') F'

/-
Proved by `(rfl)`, not `rfl`: the body of `geometricDegree` is not `@[expose]`d, so the equation is
definitional only inside this module, and downstream consumers need this lemma to pin the value.
-/
/-- The defining equation of the geometric degree: `n(F'/F)` is the degree of `F'` over the
compositum `F · k'`. -/
theorem geometricDegree_def :
    geometricDegree F k' F' = Module.finrank (constantCompositum F k' F') F' :=
  (rfl)

/-- The tower law for the compositum: `[F·k' : F] · n(F'/F) = [F' : F]`. -/
theorem finrank_constantCompositum_mul_geometricDegree :
    Module.finrank F (constantCompositum F k' F') * geometricDegree F k' F' =
      Module.finrank F F' := by
  rw [geometricDegree_def]
  exact Module.finrank_mul_finrank ..

/-- **The geometric degree is the whole degree as soon as the compositum is trivial**, that is,
when adjoining the image of `k'` to `F` adds nothing.  `geometricDegree_eq_finrank` is the
special case where `k'` maps to `F'` through `F`. -/
theorem geometricDegree_eq_finrank_of_constantCompositum_eq_bot
    (h : constantCompositum F k' F' = ⊥) :
    geometricDegree F k' F' = Module.finrank F F' := by
  rw [geometricDegree_def, h, IntermediateField.finrank_bot']

/-! ### When `k'` maps to `F'` through `F` -/

section ConstantsInBase

variable [Algebra k' F] [IsScalarTower k' F F']

/-- **The compositum is `F` itself when `k'` maps to `F'` through `F`**, as when the constants
of `F'` already lie in `F`: there is nothing to adjoin. -/
@[simp]
theorem constantCompositum_eq_bot : constantCompositum F k' F' = ⊥ :=
  le_antisymm ((constantCompositum_le_iff F k' F').2 fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k' F F']
    exact IntermediateField.algebraMap_mem _ _) bot_le

/-- **The geometric degree is the whole degree** when `k'` maps to `F'` through `F`, as when the
constants of `F'` already lie in `F`: `n(F'/F) = [F' : F]`. -/
@[simp]
theorem geometricDegree_eq_finrank : geometricDegree F k' F' = Module.finrank F F' :=
  geometricDegree_eq_finrank_of_constantCompositum_eq_bot F k' F'
    (constantCompositum_eq_bot F k' F')

end ConstantsInBase

end Compositum

/-! ### The compositum of an intermediate field with the constants -/

section IntermediateFieldCompositum

open scoped IntermediateField

variable {K : Type*} [Field k] [Field K]
  [Algebra k K] [Algebra k F] [Algebra k F'] [Algebra K F'] [Algebra F F']
  [IsScalarTower k K F'] [IsScalarTower k F F']

end IntermediateFieldCompositum

/-! ### Generators of the compositum -/

section GeneratedCompositum

variable [Field k] [Field k'] [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F']
variable [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] (F k' F')

end GeneratedCompositum

/-! ### The constants of the compositum over the original constants -/

section ConstantCompositumAlgebra

variable [CommSemiring k] [CommSemiring k'] [Algebra k k'] [SMul k F] [Algebra k F']
variable [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
variable (k F k' F')

end ConstantCompositumAlgebra

/-! ### The degree of `F' / F` when `[F·k' : F]` is known -/

section DegreeForm

variable [Semiring k] [CommSemiring k'] [Module k k'] [Algebra k' F'] [Algebra F F'] (F k' F')

/-- **The degree of `F' / F` in terms of the geometric degree**: for any `k`-module structure on
`k'`, if `[F·k' : F]` equals `Module.finrank k k'`, then
`[F' : F] = n(F'/F) · Module.finrank k k'`.

When `k' / k` is a field extension compatible with `k ⊆ F` inside `F'`, the hypothesis `h` is the
degree form `[F·k' : F] = [k' : k]` of the linear-disjointness condition on `F` and `k'` over
`k`.  It is then supplied by `TauCeti.finrank_constantCompositum_eq_finrank_of_linearDisjoint`
from `IntermediateField.LinearDisjoint`, and by
`TauCeti.finrank_constantCompositum_eq_finrank_of_isSeparable` for a separable constant field
extension over an exact constant field; it can fail for an inseparable `k' / k`.

This is the companion of Stichtenoth's Proposition 3.6.6, which splits `[F' : F]` the same way. -/
theorem finrank_eq_geometricDegree_mul_finrank_of_finrank_constantCompositum_eq
    (h : Module.finrank F (constantCompositum F k' F') = Module.finrank k k') :
    Module.finrank F F' = geometricDegree F k' F' * Module.finrank k k' := by
  rw [← finrank_constantCompositum_mul_geometricDegree F k' F', h, mul_comm]

end DegreeForm

/-! ### Linear disjointness from the constant field -/

section LinearDisjoint

variable [Field k] [Field k'] [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F']
variable [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] (F k' F')

/-- **Mathlib's linear disjointness implies the degree hypothesis**: if the constants of `F'` and
the lower function field `F` are linearly disjoint over `k` in the sense of
`IntermediateField.LinearDisjoint`, then adjoining the constants to `F` costs exactly `[k' : k]`
(both sides are `0` when `k' / k` is infinite).

This is the bridge from Mathlib's predicate to the degree form `[F·k' : F] = [k' : k]` in which the
hypothesis is carried by
`TauCeti.finrank_eq_geometricDegree_mul_finrank_of_finrank_constantCompositum_eq`,
`TauCeti.finrank_dvd_finrank_of_finrank_constantCompositum_eq` and
`TauCeti.Divisor.degree_conorm`. -/
theorem finrank_constantCompositum_eq_finrank_of_linearDisjoint
    (H : (IsScalarTower.toAlgHom k k' F').fieldRange.LinearDisjoint F) :
    Module.finrank F (constantCompositum F k' F') = Module.finrank k k' := by
  have e := (IsScalarTower.toAlgHom k k' F').equivFieldRange
  by_cases hk : Algebra.IsAlgebraic k k'
  · have halg : Algebra.IsAlgebraic k (IsScalarTower.toAlgHom k k' F').fieldRange :=
      e.isAlgebraic
    have hrank := H.adjoin_rank_eq_rank_left_of_isAlgebraic (.inl halg)
    rw [constantCompositum_def, ← IsScalarTower.toAlgHom_fieldRange k k' F',
      e.toLinearEquiv.finrank_eq]
    exact congrArg Cardinal.toNat hrank
  · have hk' : ¬ Module.Finite k k' := fun _ ↦ hk (Algebra.IsAlgebraic.of_finite k k')
    rw [Module.finrank_of_not_finite hk', Module.finrank_of_not_finite]
    intro hfin
    have h2 : Module.rank k (IsScalarTower.toAlgHom k k' F').fieldRange ≤
        Module.rank F (constantCompositum F k' F') := H.rank_left_le_adjoin_rank
    have := Module.rank_lt_aleph0_iff.mp (h2.trans_lt (Module.rank_lt_aleph0_iff.mpr hfin))
    exact hk' (Module.Finite.equiv e.symm.toLinearEquiv)

/-- **Adjoining a separable constant field extension to the lower function field preserves
finrank**, provided the constant field downstairs is exact: `[F·k' : F] = [k' : k]`, which for
finite `k' / k` is the degree form of linear disjointness of `F` and `k'` over `k`.

This is the degree consequence of Stichtenoth's Proposition 3.6.1(b); that proposition's own
statement — the persistence over `k'` of linear independence over `k` — is
`TauCeti.linearIndependent_algebraMap_comp_of_isIntegrallyClosedIn`.

The statement is over the full compatible tower: `k` embeds in `F` and in `k'`, and the two
routes `k → F → F'` and `k → k' → F'` agree. -/
theorem finrank_constantCompositum_eq_finrank_of_isSeparable (hex : IsIntegrallyClosedIn k F)
    [Algebra.IsSeparable k k'] :
    Module.finrank F (constantCompositum F k' F') = Module.finrank k k' :=
  finrank_constantCompositum_eq_finrank_of_linearDisjoint F k' F'
    (linearDisjoint_fieldRange_of_isIntegrallyClosedIn hex)

end LinearDisjoint

/-! ### The geometric degree after extending the constants -/

section ConstantExtension

variable [Field k'] [Algebra k' F'] [Algebra F F'] (F k' F')
variable {Ω : Type*} [Field Ω] [Algebra F Ω] [Algebra F' Ω] [IsScalarTower F F' Ω]
variable [Algebra k' Ω] [IsScalarTower k' F' Ω]


end ConstantExtension

end TauCeti
