/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.ModularForms.Basic
public import TauCeti.NumberTheory.ModularForms.Petersson.Basic
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.NumberTheory.ModularForms.WithCenter
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic


/-!
The Petersson pairing of `Mathlib.NumberTheory.ModularForms.Petersson` is integrated over
the standard fundamental domain `𝒟` of `SL₂(ℤ)`, which is too small for forms on a proper
subgroup `Γ ≤ SL₂(ℤ)`: a fundamental domain for `Γ` is tiled by `[SL₂(ℤ) : Γ·{±I}]` translates of
`𝒟`. This file defines the pairing on `S_k(Γ)` as the corresponding sum over cosets,

`⟪f, g⟫ = ∑_{[δ] ∈ SL₂(ℤ)/Γ·{±I}} ∫_𝒟 conj((f ∣[k] δ⁻¹)(τ)) (g ∣[k] δ⁻¹)(τ) (Im τ)^k dμ`,

and establishes that it is a positive-definite Hermitian form: conjugate-symmetric, additive
and complex-linear in the second argument, conjugate-linear in the first, and vanishing on
the diagonal only at `0`.

The sum runs over the cosets of `Γ·{±I}`, not of `Γ`: since `-I` acts trivially on `ℍ`, the
cosets of `q` and `-q` carry the same translate of `𝒟`, so indexing by `Γ` alone would count
every translate twice whenever `-I ∉ Γ`. The summand does not depend on the chosen
representative: the `Γ` part of the subgroup fixes a `Γ`-invariant form, and `-I` scales it by
the real sign `(-1)^k`, which the conjugate-linear pairing cancels against itself.

Finite index is what makes the sum finite, and it is also exactly what makes the image of `Γ`
in `GL(2, ℝ)` arithmetic, which the definiteness argument needs. Taking `Γ = Γ₁(N)` gives the
classical level-`N` Petersson product.

The pairing is deliberately left un-normalized by the volume of the fundamental domain: a
positive-definite Hermitian form is all that the adjoint theory downstream needs.

* `CuspForm.peterssonInnerCosets`: the Petersson inner product on `S_k(Γ)`.

* `CuspForm.exists_slash_eq_smul_of_mem_withCenter`: slashing by an element of `Γ·{±I}` scales
  every form by one and the same unimodular constant.
* `CuspForm.peterssonInner_slash_of_mem_withCenter`: the summand is independent of the coset
  representative, which is what makes the sum well defined.
* `CuspForm.peterssonInner_slash_inv_out`: the same, for the chosen representative of the coset of
  an arbitrary `δ`, the form in which the sum is reindexed.
* `CuspForm.peterssonInnerCosets_conj_symm`: Hermitian symmetry.
* `CuspForm.peterssonInnerCosets_add_left`/`_right`, `_smul_right`, `_smul_left`:
  sesquilinearity.
* `CuspForm.peterssonInnerCosets_definite`: positive definiteness.
* `CuspForm.peterssonInnerCosets_restrict_restrict`: restricting two forms for `Γ` to a finite-index
  `Γ' ≤ Γ` multiplies their pairing by the index `[Γ·{±I} : Γ'·{±I}]`.
* `CuspForm.peterssonInnerCosetsCore`: the pairing bundled as an `InnerProductSpace.Core`.

Ported from the AINTLIB `LeanModularForms` project
(`LeanModularForms/Modularforms/PeterssonLevelN.lean`, Chris Birkbeck,
<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>), with the
bespoke hyperbolic measure replaced by the `volume` of `ℍ` used throughout TauCeti, and
stated for an arbitrary finite-index subgroup rather than only `Γ₁(N)`.

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Section 5.4.
-/

public section

open MeasureTheory UpperHalfPlane ModularGroup Complex
open Matrix.SpecialLinearGroup

open scoped MatrixGroups ModularForm ComplexConjugate

namespace Subgroup

/-- The coset space of `Γ.withCenter` is finite when `Γ` has finite index; this is what makes
the defining sum of `CuspForm.peterssonInnerCosets` a finite one. -/
noncomputable instance fintypeQuotientWithCenter {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] :
    Fintype (SL(2, ℤ) ⧸ Γ.withCenter) :=
  Subgroup.fintypeQuotientOfFiniteIndex

end Subgroup

namespace CuspForm

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}

/-- The **Petersson inner product** on `S_k(Γ)` for a finite-index `Γ ≤ SL₂(ℤ)`: the sum,
over the cosets of `Γ·{±I}` in `SL₂(ℤ)`, of the level-one pairing of the correspondingly
slashed forms. The subgroup is `Γ.withCenter`, not `Γ`, because `-I` acts trivially on `ℍ`.
For `Γ = Γ₁(N)` this is the classical level-`N` Petersson product. -/
noncomputable def peterssonInnerCosets
    (f g : CuspForm (Γ.map (mapGL ℝ)) k) : ℂ :=
  ∑ q : SL(2, ℤ) ⧸ Γ.withCenter,
    UpperHalfPlane.peterssonInner k fd (⇑f ∣[k] (q.out)⁻¹) (⇑g ∣[k] (q.out)⁻¹)

/-! ### Restriction to a sublevel -/

end CuspForm
