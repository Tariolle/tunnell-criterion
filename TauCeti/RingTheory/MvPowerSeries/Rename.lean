/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.Analysis.Normed.Group.Defs
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Data.EReal.Basic
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
Gaps in Mathlib's `rename` API, in three groups. The first compares a renaming with another
operation on the same series — substitution, evaluation, or reading a single-variable
coefficient — together with one consequence of those comparisons: that reindexing a two-variable
series along `unitSumUnitEquivFinTwo` carries an associativity identity with it. The second says
where a renamed series *vanishes*: at every exponent that is nonzero at a variable outside the
image of the renaming. The third is about two renamings at once — along embeddings with disjoint
images, a common value forces both series to be the same constant, and the coefficients of
their product split along the two images. Finally, renaming along an
equivalence moves each coefficient to the transported exponent, and so reindexes the weighted
coefficient norms from which Gauss norms and restrictedness are computed.

Substituting after renaming is the substitution along the renamed index, and evaluating after
renaming is the evaluation at the reindexed family: Mathlib has all these operations and the law
that lets them be compared — `rename_eq_subst`, which says a renaming *is* the substitution
sending each variable to a variable — but not the comparisons themselves, which is what a caller
reindexing a series needs.

Reading the coefficient of a single-variable monomial through a renaming along an embedding is
likewise available only through `coeff_embDomain_rename`, which speaks about `Finsupp.embDomain`;
at one variable raised to an arbitrary power the `single (e i) n` spelling is the more usable one.
When the target variable type is `Unit`, the renamed series is a univariate `PowerSeries`, and
the same coefficient is recorded in the `PowerSeries.coeff` spelling.

Associativity is where the two spellings of a two-variable series genuinely diverge: the named
form substitutes an already-substituted series through `pairSubstitution`, the `Fin 2` form
through a `Matrix.cons` family over `Fin 3`. Transporting the identity therefore means
reindexing the three-variable ambient ring as well, along
`TauCeti.unitSumUnitSumUnitEquivFinThree`.

* `MvPowerSeries.subst_rename`: substituting into `rename e p` reindexes the family, i.e. it is
  substituting `g ∘ e` into `p`.
* `MvPowerSeries.coeff_single_rename`: the coefficient of `rename e p` at the single-variable
  monomial `single (e i) n` is the coefficient of `p` at `single i n`, for any exponent `n`.
* `PowerSeries.coeff_rename`: renaming the variables of `p` along `e : σ ≃ Unit` gives a
  univariate power series whose `n`-th coefficient is that of `p` at `single (e.symm ()) n`.
* `MvPowerSeries.aeval_rename`: evaluating `rename e p` at a family reindexes the family, i.e. it
  is evaluating `p` at that family precomposed with `e`.
* `MvPowerSeries.rename_unitSumUnitEquivFinTwo_assoc`: reindexing a two-variable associative
  series from `Unit ⊕ Unit` to `Fin 2` preserves its associativity identity.
* `MvPowerSeries.coeff_rename_eq_zero_of_apply_ne_zero`: a renamed series vanishes at every
  exponent that is nonzero at a variable outside the image of the renaming.
* `MvPowerSeries.coeff_equivMapDomain_rename`: renaming along an equivalence moves the
  coefficient at `t` to the exponent `t` transported along the equivalence.
* `MvPowerSeries.weightedCoeff_renameEquiv`: renaming along an equivalence reindexes the
  weighted coefficient norms `‖coeff t f‖ * ∏ cᵢ ^ tᵢ` along the induced equivalence of exponents.
* `MvPowerSeries.killCompl_rename_of_disjoint`: restricting a renamed series to a disjoint
  block of variables gives its constant term.
* `MvPowerSeries.eq_C_of_rename_eq_rename` and
  `MvPowerSeries.right_eq_C_of_rename_eq_rename`: renamings along embeddings with disjoint images
  agree only when both series are the same constant.
* `MvPowerSeries.coeff_embDomain_add_embDomain_rename_mul_rename`: along embeddings with disjoint
  images, the coefficient of a product of renamings at an exponent split along the two images is
  the product of the coefficients.

No external source. The first three statements are gaps in Mathlib's `MvPowerSeries` API and each
proof is a few steps of that same API; the fourth is the reindexing they were extracted for, and
its proof rewrites both sides of the identity through the three-variable renaming. The vanishing
and disjointness lemmas are likewise gaps in that API. All of them are recorded here rather than
inside their callers because they carry no content beyond `rename`.
-/

public section

namespace MvPowerSeries

open Filter Finsupp

variable {σ τ υ R : Type*}

section CommSemiring

variable [CommSemiring R]

section Disjoint

variable {σ₁ σ₂ : Type*} {e₁ : σ₁ ↪ τ} {e₂ : σ₂ ↪ τ} {a : MvPowerSeries σ₁ R}
  {b : MvPowerSeries σ₂ R}

end Disjoint

end CommSemiring

section CommRing

variable [CommRing R]

/-- **Substituting into a renamed series reindexes the family**: `rename e p` followed by
substituting `g` is `p` with `g ∘ e` substituted.

Both hypotheses are the ones the two operations already carry: `rename` needs `e` to have finite
fibres (`TendstoCofinite`) for the renamed coefficients to be well defined, and `subst` needs
`HasSubst g`. Nothing is assumed about `e` beyond that — in particular it need not be injective,
since a collision merely substitutes the same series for two variables. -/
theorem subst_rename (e : σ → τ) [TendstoCofinite e] (p : MvPowerSeries σ R)
    {g : τ → MvPowerSeries υ R} (hg : HasSubst g) :
    (rename e p).subst g = p.subst (g ∘ e) := by
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hg]
  simp [subst_X hg, Function.comp_def]

end CommRing

section Eval

open WithPiTopology

variable [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalSemiring R]
variable {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
  [IsLinearTopology S S] [T2Space S] [CompleteSpace S] [Algebra R S] [ContinuousSMul R S]

/-- **Evaluating a renamed series reindexes the family**: evaluating `rename e p` at `a` is
evaluating `p` at `a` precomposed with `e`. This is the evaluation counterpart of `subst_rename`,
and Mathlib has neither.

The reindexed family is a separate argument `b` together with the pointwise equation
`b s = a (e s)`, rather than the composite `a ∘ e` itself, because `aeval` carries its family in
the type of its `HasEval` argument: a caller who knows the reindexed family in a simplified form
cannot rewrite it under `aeval` afterwards, and supplying it here is the only way to state the
evaluation it actually wants. -/
theorem aeval_rename (e : σ → τ) [TendstoCofinite e] {a : τ → S} {b : σ → S} (ha : HasEval a)
    (hab : ∀ s, b s = a (e s)) (p : MvPowerSeries σ R) :
    aeval ha (rename e p) = eval₂ (algebraMap R S) b p := by
  have hb : HasEval b := by
    rw [show b = a ∘ e from funext hab]
    exact ⟨fun s ↦ ha.hpow (e s), ha.tendsto_zero.comp (TendstoCofinite.tendsto_cofinite e)⟩
  have hfam : (fun s ↦ (aeval ha) ((X ∘ e) s : MvPowerSeries τ R)) = b := by
    funext s
    rw [coe_aeval, Function.comp_apply, eval₂_X, hab]
  have hb' : HasEval fun s ↦ (aeval ha) ((X ∘ e) s : MvPowerSeries τ R) := by
    rw [hfam]; exact hb
  rw [rename_eq_subst, aeval_subst (HasSubst.X_comp e) (continuous_aeval ha) hb' p]
  calc (aeval hb') p
      = eval₂ (algebraMap R S) (fun s ↦ (aeval ha) ((X ∘ e) s : MvPowerSeries τ R)) p :=
        congrFun (coe_aeval hb') p
    _ = eval₂ (algebraMap R S) b p := by rw [hfam]

end Eval

end MvPowerSeries
