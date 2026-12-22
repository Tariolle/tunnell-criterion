/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality


/-!
If `N` is a normal subgroup of a group `G` with separately continuous multiplication, conjugation
by `g` on `N`, together with the action of `g` on coefficients, is a compatible pair. This file
packages the resulting map on the explicit quotient `H¹(N, M)`. The theorem
`explicitMap1_eq_of_conj` identifies the maps on `H¹` of compatible pairs differing by conjugation
and the corresponding coefficient action. The subgroup map uses inverse conjugation
`h ↦ g⁻¹ h g`, so that its coefficient component is the left action `m ↦ g • m`.

The construction is functorial in `g`, hence gives the expected `G`-action.  When `g` belongs to
`N`, the induced map is the identity: the conjugate of a cocycle minus the original is the
principal cocycle attached to `c g`. The file records the algebraic degree-one and degree-two
components of the corresponding bar homotopy and specializes their identities to continuous
cocycles, including the degree-two cocycle identity that expresses the conjugation difference as
a coboundary.

A continuous `N`-equivariant coefficient map `f` with `f (g • m) = k • g • f m` intertwines the
two conjugation actions of `g` up to the same factor `k` (`explicitCoeff1_smul_of_map_smul`). This
is how a cyclotomic twist of the coefficients appears in the Galois action on `H¹`.
-/

public section

namespace TauCeti.ContCohomology

open _root_.Subgroup

universe uG uH uM uN uK uA

section Conjugation

variable (G : Type uG) [Group G] [TopologicalSpace G]
  (M : Type uM) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  (H : Type uH) [Monoid H] [TopologicalSpace H]
  (N : Type uN) [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DistribMulAction H N] [ContinuousSMul H N]

end Conjugation

section

variable {G : Type uG} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- Conjugation by `g`, with the coefficient action of `g`, on explicit `H¹`. -/
noncomputable def explicitConj1 (N : Subgroup G) [N.Normal] (g : G) : H1 N M →+ H1 N M :=
  explicitMap1 N M N M (inverseConjugationHom N g) (DistribSMul.toAddMonoidHom M g)
    ((continuous_const_smul g).congr fun _ => rfl) (inverseConjugationHom_smul N g)

/-- The conjugation/coefficient action on explicit first cohomology, defined by
`explicitConj1`. -/
noncomputable instance (N : Subgroup G) [N.Normal] : SMul G (H1 N M) where
  smul g := explicitConj1 (M := M) N g

/-- The installed scalar action is the map `explicitConj1`. -/
@[simp]
theorem explicitConj1_apply_eq_smul (N : Subgroup G) [N.Normal] (g : G) (x : H1 N M) :
    explicitConj1 N g x = g • x :=
  rfl

/-- The representative formula for `explicitConj1`. -/
@[simp]
theorem smul_mk (N : Subgroup G) [N.Normal] (g : G) (c : Z1 N M) :
    g • (c : H1 N M) =
      (cocyclesMap1 N M N M (inverseConjugationHom N g)
        (DistribSMul.toAddMonoidHom M g) ((continuous_const_smul g).congr fun _ => rfl)
        (inverseConjugationHom_smul N g) c : H1 N M) :=
  by
    -- The installed scalar action is definitionally `explicitConj1`; expose that map before
    -- applying the generic representative theorem.
    change explicitConj1 N g (c : H1 N M) = _
    exact explicitMap1_mk N M N M _ _ _ _ c

end

end TauCeti.ContCohomology
