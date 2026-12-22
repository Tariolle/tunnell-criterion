/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Category.ModuleCat.Topology.Homology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExactCochains.Basic
public import Backport.Patch.Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite


/-!
Let `G` be a locally compact group (for instance a profinite group) and let
`0 → X₁ → X₂ → X₃ → 0` be a topologically short exact sequence of topological representations
(`CategoryTheory.ShortComplex.TopShortExact`): `X₁ → X₂` is a topological embedding, the sequence
is exact at `X₂`, `X₂ → X₃` has a continuous set-theoretic section, and `G` acts jointly
continuously on `X₂`. Then there is a long exact sequence

```text
⋯ → Hⁿ(G, X₁) → Hⁿ(G, X₂) → Hⁿ(G, X₃) --δ--> Hⁿ⁺¹(G, X₁) → Hⁿ⁺¹(G, X₂) → ⋯
```

of Mathlib's canonical continuous cohomology `continuousCohomology n`, natural in the short exact
sequence. This applies to compact coefficients, for which the section exists whenever the
modules are profinite as additive groups
(`AddMonoidHom.exists_continuous_section_of_surjective`), and to sequences such as
`0 → T → V → V/T → 0` for a lattice `T` in a `ℚ_p`-vector space, where the quotient is discrete.
For discrete coefficients it is the long exact sequence of
`TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence`.

The connecting map `δ` is the snake-lemma connecting map of the short exact sequence of
homogeneous continuous cochains (`TopShortExact.cochains_shortExact_moduleCat`), after
forgetting topologies; `CategoryTheory.ShortComplex.mapHomologyIso` identifies the homology of the
forgotten complexes with the underlying modules of continuous cohomology. For non-discrete
coefficients the cohomology modules carry non-discrete topologies, and `δ` is stated as a linear
map, a morphism of `ModuleCat R`, between their underlying modules.

* `CategoryTheory.ShortComplex.TopShortExact.delta`: the connecting map
  `Hⁿ(G, X₃) ⟶ Hⁿ⁺¹(G, X₁)` of underlying modules.

* `CategoryTheory.ShortComplex.TopShortExact.delta_apply`: `δ` on representatives: lift a cocycle
  on `X₃` to a cochain on `X₂`, differentiate, and read the result as a cocycle on `X₁`; such
  representatives exist by `CategoryTheory.ShortComplex.TopShortExact.exists_delta_witness`.
* `CategoryTheory.ShortComplex.TopShortExact.longExact_exact₁`, `longExact_exact₂` and
  `longExact_exact₃`: exactness at `Hⁿ⁺¹(G, X₁)`, `Hⁿ(G, X₂)` and `Hⁿ(G, X₃)`.
* `CategoryTheory.ShortComplex.TopShortExact.delta_naturality`: a morphism of topologically short
  exact sequences commutes with `δ`.

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter II, §7, Lemma 2.7.2.
* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Princeton University Press (2000),
  Appendix B, §2, Definition 2.1.
-/

public section

open CategoryTheory

namespace CategoryTheory.ShortComplex.TopShortExact

open _root_.ContinuousCohomology TauCeti.ContinuousCohomology

universe u v

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {S : ShortComplex (TopRep.{v} R G)} (hS : S.TopShortExact)

/-- **The connecting map of continuous cohomology** `δ : Hⁿ(G, X₃) ⟶ Hⁿ⁺¹(G, X₁)` attached to a
topologically short exact sequence `0 → X₁ → X₂ → X₃ → 0`, in every degree `n`, as a linear map
of the underlying modules. It is the snake-lemma connecting map of the short exact sequence of
homogeneous continuous cochains (`delta_def`), and is computed on representatives by
`delta_apply`. -/
noncomputable def delta (n : ℕ) :
    (forget₂ (TopModuleCat R) (ModuleCat R)).obj (continuousCohomology n S.X₃) ⟶
      (forget₂ (TopModuleCat R) (ModuleCat R)).obj (continuousCohomology (n + 1) S.X₁) :=
  ((S.X₃.homogeneousCochains.sc n).mapHomologyIso (forget₂ (TopModuleCat R) (ModuleCat R))).inv ≫
    hS.cochains_shortExact_moduleCat.δ n (n + 1) rfl ≫
      ((S.X₁.homogeneousCochains.sc (n + 1)).mapHomologyIso
        (forget₂ (TopModuleCat R) (ModuleCat R))).hom

/-- `δ` is the connecting map of the snake lemma for the forgotten short exact sequence of
homogeneous-cochain complexes, conjugated by the identifications
`CategoryTheory.ShortComplex.mapHomologyIso` of the homology of the forgotten complexes with the
underlying modules of continuous cohomology. -/
theorem delta_def (n : ℕ) :
    hS.delta n =
      ((S.X₃.homogeneousCochains.sc n).mapHomologyIso
          (forget₂ (TopModuleCat R) (ModuleCat R))).inv ≫
        hS.cochains_shortExact_moduleCat.δ n (n + 1) rfl ≫
          ((S.X₁.homogeneousCochains.sc (n + 1)).mapHomologyIso
            (forget₂ (TopModuleCat R) (ModuleCat R))).hom :=
  (rfl)

end CategoryTheory.ShortComplex.TopShortExact
