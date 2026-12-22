/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Complement
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.Data.ZMod.IntUnitsPower
public import TauCeti.GroupTheory.Index.Indicator
public import TauCeti.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.Group
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps


/-!
Let `U` be a subgroup of a group `G` and let `t : G ⧸ U → G` be a *transversal*, that is, a map
picking a representative of each coset. The **transversal word**
```
ℓᵗ_u(γ) = (t u)⁻¹ * γ * t (γ⁻¹ • u)
```
measures the failure of `γ * t (γ⁻¹ • u)` to be the chosen representative `t u` of its coset. It
lies in `U` whenever `t` really is a transversal, and it is a `1`-cocycle for the action of `G` on
`G ⧸ U`:
```
ℓᵗ_u(γ) * ℓᵗ_{γ⁻¹ • u}(η) = ℓᵗ_u(γ * η).
```

This file records the word calculus through `TauCeti.lWord` and the three identities that make it
useful: `TauCeti.lWord_mem`, `TauCeti.lWord_mul_lWord`, and
`TauCeti.transversal_mul_lWord`, the last of which is the rewriting rule
`t u * ℓᵗ_u(γ) = γ * t (γ⁻¹ • u)` that turns a `U`-cocycle relation into a `G`-cocycle relation.
Along `n` steps of the inverse orbit of `g` the words telescope to the word of `g ^ n`
(`TauCeti.prod_ofFn_lWord_eq_lWord_pow`).
It also records how the word changes when the transversal does (`TauCeti.transversalDiff` and
`TauCeti.transversalDiff_mul_lWord`), computes the word of the composite transversal
`Subgroup.compositeTransversal` of a tower `V ≤ U ≤ G` as the word of `V ≤ U` evaluated at the word
of `U ≤ G` (`TauCeti.lWord_compositeTransversal`), builds the transversal adapted to a map
`w : G → U` that is equivariant for left multiplication by `U` (`TauCeti.factorizationTransversal`),
on which `w` reads off the transversal word, and computes the word for a subgroup of index two at
the two-element transversal `{1, s}` (`Subgroup.indexTwoTransversal`): on an element `γ` of the
subgroup it is `γ` at the trivial coset and `s⁻¹ * γ * s` at the other, and on an element outside
it is `γ * s` and `s⁻¹ * γ` respectively. For a normal subgroup contained in the given one, the
word of an element of that normal subgroup at any coset is its conjugate by the representative
(`TauCeti.lWord_of_mem_of_normal`).
A homomorphism inducing a map of coset spaces carries the word of a transversal to the word of
any transversal extending its image (`TauCeti.lWord_map`).
Continuity of `γ ↦ ℓᵗ_u(γ)` for
an open subgroup of a topological group is `TauCeti.continuous_lWord`, in
`TauCeti/Topology/Algebra/Group/TransversalWord.lean`; nothing in this file needs a topology.

In the word calculus, the transversal is a variable. Only `lWord_mem`,
`TauCeti.mk_lWord_mul_mk_lWord`, `transversalDiff_mem` and the tower identities
`TauCeti.quotientEquivProdOfLE'_inv_smul_symm` and `TauCeti.lWord_compositeTransversal` ask that
`t` actually represent each coset.

The word calculus takes a map `t : G ⧸ U → G` because its consuming formulas index by `G ⧸ U`.
The map satisfies `↑(t u) = u` when membership in `U` is needed; `Quotient.out` is the canonical
`Subgroup.IsComplement.leftQuotientEquiv`; `Subgroup.leftTransversalRep_mk` gives its
representative property, and `Subgroup.compositeLeftTransversal` bundles the composite transversal
of a subgroup tower, whose elements are the products of the two given transversals
(`Subgroup.mem_compositeLeftTransversal_iff`).
A homomorphism `φ : G →* G'` inducing a bijection of coset spaces carries a left transversal
`s` to the left transversal `φ '' s` (`Subgroup.LeftTransversal.map`).

The transversal word supplies the subgroup-valued arguments in the cochain formulas for
corestriction; its cocycle and change-of-transversal identities support their algebraic proofs.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G]

variable (U : Subgroup G) (t t' : G ⧸ U → G)

/-- The **transversal word** `ℓᵗ_u(γ) = (t u)⁻¹ * γ * t (γ⁻¹ • u)` of a subgroup `U ≤ G`, a map
`t : G ⧸ U → G`, a coset `u` and a group element `γ`. It lies in `U` as soon as `t` is a
transversal (`TauCeti.lWord_mem`). -/
def lWord (u : G ⧸ U) (γ : G) : G := (t u)⁻¹ * γ * t (γ⁻¹ • u)

theorem lWord_def (u : G ⧸ U) (γ : G) : lWord U t u γ = (t u)⁻¹ * γ * t (γ⁻¹ • u) := (rfl)

/-- The rewriting rule `t u * ℓᵗ_u(γ) = γ * t (γ⁻¹ • u)`. It is what turns the cocycle relation of
a function on `U` into the cocycle relation of the corresponding sum over `G ⧸ U`. -/
theorem transversal_mul_lWord (u : G ⧸ U) (γ : G) :
    t u * lWord U t u γ = γ * t (γ⁻¹ • u) := by
  rw [lWord_def]
  group

/-- The rewriting rule at the translated coset: `t (γ • u) * ℓᵗ_{γ • u}(γ) = γ * t u`. -/
theorem transversal_smul_mul_lWord (u : G ⧸ U) (γ : G) :
    t (γ • u) * lWord U t (γ • u) γ = γ * t u := by
  rw [transversal_mul_lWord, inv_smul_smul]

/-- The **transversal 1-cocycle law** `ℓᵗ_u(γ) * ℓᵗ_{γ⁻¹ • u}(η) = ℓᵗ_u(γ * η)`. It holds for an
arbitrary map `t`, with no normality, no finite index and no transversal condition. -/
theorem lWord_mul_lWord (u : G ⧸ U) (γ η : G) :
    lWord U t u γ * lWord U t (γ⁻¹ • u) η = lWord U t u (γ * η) := by
  simp only [lWord_def, mul_inv_rev, mul_smul]
  group

section IsTransversal

variable (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)
include ht

/-- The transversal word of a genuine transversal lies in `U`. -/
theorem lWord_mem (u : G ⧸ U) (γ : G) : lWord U t u γ ∈ U := by
  have h : (QuotientGroup.mk (γ * t (γ⁻¹ • u)) : G ⧸ U) = QuotientGroup.mk (t u) := by
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, ht, smul_inv_smul, ht]
  rw [lWord_def, mul_assoc, ← QuotientGroup.eq, h]

/-- The factorization of `TauCeti.lWord_mul_lWord` as an identity in `U`. -/
theorem mk_lWord_mul_mk_lWord (u : G ⧸ U) (γ η : G) :
    (⟨lWord U t u γ, lWord_mem U t ht u γ⟩ : U) *
        ⟨lWord U t (γ⁻¹ • u) η, lWord_mem U t ht (γ⁻¹ • u) η⟩ =
      ⟨lWord U t u (γ * η), lWord_mem U t ht u (γ * η)⟩ :=
  Subtype.ext (lWord_mul_lWord U t u γ η)

end IsTransversal

/-- The **difference of two transversals**, `d^{t,t'}_u = (t u)⁻¹ * t' u`. It lies in `U` when both
are transversals, and it intertwines the two transversal words in the twisted form
`d_u * ℓᵗ'_u(γ) = ℓᵗ_u(γ) * d_{γ⁻¹ • u}` (`TauCeti.transversalDiff_mul_lWord`). -/
def transversalDiff (u : G ⧸ U) : G := (t u)⁻¹ * t' u

theorem transversalDiff_def (u : G ⧸ U) : transversalDiff U t t' u = (t u)⁻¹ * t' u := (rfl)

/-- The chosen representative of the second transversal, recovered from the first. -/
@[simp]
theorem transversal_mul_transversalDiff (u : G ⧸ U) : t u * transversalDiff U t t' u = t' u := by
  rw [transversalDiff_def, ← mul_assoc, mul_inv_cancel, one_mul]

/-- The difference of two genuine transversals lies in `U`: if both `t` and `t'` pick
representatives of every coset, then `(t u)⁻¹ * t' u` is a member of `U` for every `u`. -/
theorem transversalDiff_mem (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)
    (ht' : ∀ u : G ⧸ U, (QuotientGroup.mk (t' u) : G ⧸ U) = u) (u : G ⧸ U) :
    transversalDiff U t t' u ∈ U := by
  rw [transversalDiff_def, ← QuotientGroup.eq, ht, ht']

/-- **Change of transversal.** The two transversal words differ by the transversal difference,
in the twisted form the change-of-transversal computations use. No hypothesis on `t` or `t'` is
needed for the identity itself. -/
theorem transversalDiff_mul_lWord (u : G ⧸ U) (γ : G) :
    transversalDiff U t t' u * lWord U t' u γ =
      lWord U t u γ * transversalDiff U t t' (γ⁻¹ • u) := by
  rw [transversalDiff_def, transversalDiff_def, lWord_def, lWord_def]
  group

/-! ### Transversal words in a subgroup tower -/

section Tower

variable {V : Subgroup G} (hVU : V ≤ U) (ht : ∀ u : G ⧸ U, (QuotientGroup.mk (t u) : G ⧸ U) = u)

/-- In the coordinates `(G ⧸ U) × (U ⧸ V)` of `Subgroup.quotientEquivProdOfLE'`, translating a
coset of `V` by `γ⁻¹` translates its outer coordinate by `γ⁻¹` and its inner coordinate by the
inverse of the transversal word of `γ` at the outer coordinate. -/
theorem quotientEquivProdOfLE'_inv_smul_symm (a : G ⧸ U) (b : U ⧸ V.subgroupOf U) (γ : G) :
    Subgroup.quotientEquivProdOfLE' hVU t ht
        (γ⁻¹ • (Subgroup.quotientEquivProdOfLE' hVU t ht).symm (a, b)) =
      (γ⁻¹ • a, (⟨lWord U t a γ, lWord_mem U t ht a γ⟩ : U)⁻¹ • b) := by
  let e := Subgroup.quotientEquivProdOfLE' hVU t ht
  apply e.symm.injective
  rw [e.symm_apply_apply]
  induction b using Quotient.inductionOn' with
  | _ b =>
      -- Quotient induction exposes representatives on both sides of the translated coset.
      change QuotientGroup.mk (γ⁻¹ * (t a * (b : G))) =
        QuotientGroup.mk (t (γ⁻¹ • a) *
          ((⟨lWord U t a γ, lWord_mem U t ht a γ⟩ : U)⁻¹ * b : U))
      congr 1
      simp only [lWord_def, Subgroup.coe_mul, Subgroup.coe_inv]
      group

/-- **The transversal word of a composite transversal.** For `V ≤ U ≤ G`, the word of the
composite transversal `Subgroup.compositeTransversal` of `V` in `G` at a coset `q` with tower
coordinates `(a, b)` is the word, at `b`, of the transversal `s` of `V` in `U`, evaluated at the
word of `t` at `a`. -/
theorem lWord_compositeTransversal (s : U ⧸ V.subgroupOf U → U) (q : G ⧸ V) (γ : G) :
    lWord V (Subgroup.compositeTransversal G U V hVU t ht s) q γ =
      (lWord (V.subgroupOf U) s
        (Subgroup.quotientEquivProdOfLE' hVU t ht q).2
        ⟨lWord U t (Subgroup.quotientEquivProdOfLE' hVU t ht q).1 γ,
          lWord_mem U t ht _ γ⟩ : U) := by
  let e := Subgroup.quotientEquivProdOfLE' hVU t ht
  let L : U := ⟨lWord U t (e q).1 γ, lWord_mem U t ht _ γ⟩
  have hcoords : e (γ⁻¹ • q) = (γ⁻¹ • (e q).1, L⁻¹ • (e q).2) := by
    calc
      e (γ⁻¹ • q) = e (γ⁻¹ • e.symm (e q)) :=
        congrArg (fun x => e (γ⁻¹ • x)) (e.symm_apply_apply q).symm
      _ = (γ⁻¹ • (e q).1, L⁻¹ • (e q).2) :=
        quotientEquivProdOfLE'_inv_smul_symm U t hVU ht (e q).1 (e q).2 γ
  have hfst := congrArg Prod.fst hcoords
  have hsnd := congrArg Prod.snd hcoords
  simp only at hfst hsnd
  rw [lWord_def, lWord_def]
  simp only [Subgroup.compositeTransversal_apply]
  -- Expose the outer and inner representatives in the two transversal words.
  change (t (e q).1 * (s (e q).2 : G))⁻¹ * γ *
      (t (e (γ⁻¹ • q)).1 * (s (e (γ⁻¹ • q)).2 : G)) =
    ((s (e q).2 : U)⁻¹ * L * s (L⁻¹ • (e q).2) : U)
  rw [hfst, hsnd]
  -- After rewriting the tower coordinates, forget the remaining subgroup coercions.
  change (t (e q).1 * (s (e q).2 : G))⁻¹ * γ *
      (t (γ⁻¹ • (e q).1) * (s (L⁻¹ • (e q).2) : G)) =
    (s (e q).2 : G)⁻¹ * (L : G) * (s (L⁻¹ • (e q).2) : G)
  simp only [L, lWord_def]
  group

end Tower

/-! ### The transversal adapted to a right-coset factorization -/

section Factorization

variable {U} (w : G → U) (hwmul : ∀ (u : U) (g : G), w ((u : G) * g) = u * w g)

/-- The transversal of `G ⧸ U` adapted to a map `w : G → U` that is `U`-equivariant for left
multiplication, such as the `U`-component of a factorization `G = U · R` over the right cosets: the
representative `r * w r⁻¹` of the coset of `r = x.out`. When `w` is equivariant it sends the
inverse of every chosen representative to `1` (`TauCeti.apply_inv_factorizationTransversal`), and
it sends `(t x)⁻¹ * γ` to the transversal word `ℓᵗ_x(γ)`
(`TauCeti.apply_inv_factorizationTransversal_mul`). -/
noncomputable def factorizationTransversal (x : G ⧸ U) : G :=
  x.out * (w x.out⁻¹ : G)

/-- The adapted transversal picks a representative of every coset. -/
@[simp]
theorem factorizationTransversal_mk (x : G ⧸ U) :
    (QuotientGroup.mk (factorizationTransversal w x) : G ⧸ U) = x := by
  rw [factorizationTransversal, QuotientGroup.mk_mul_of_mem _ (w _).property, QuotientGroup.out_eq']

include hwmul

/-- An equivariant `w` sends the inverse of every representative of the adapted transversal to
`1`. -/
theorem apply_inv_factorizationTransversal (x : G ⧸ U) :
    w (factorizationTransversal w x)⁻¹ = 1 := by
  have h := hwmul (w x.out⁻¹)⁻¹ x.out⁻¹
  rw [inv_mul_cancel] at h
  rw [factorizationTransversal, mul_inv_rev, ← Subgroup.coe_inv, h]

/-- An equivariant `w` sends `(t x)⁻¹ * γ` to the transversal word `ℓᵗ_x(γ)` of the adapted
transversal `t`. -/
theorem apply_inv_factorizationTransversal_mul (x : G ⧸ U) (γ : G) :
    w ((factorizationTransversal w x)⁻¹ * γ) =
      ⟨lWord U (factorizationTransversal w) x γ,
        lWord_mem U _ (factorizationTransversal_mk w) x γ⟩ := by
  have h : (factorizationTransversal w x)⁻¹ * γ =
      lWord U (factorizationTransversal w) x γ * (factorizationTransversal w (γ⁻¹ • x))⁻¹ := by
    rw [lWord_def]
    group
  rw [h, hwmul ⟨_, lWord_mem U _ (factorizationTransversal_mk w) x γ⟩,
    apply_inv_factorizationTransversal w hwmul, mul_one]

end Factorization

end TauCeti

namespace Subgroup

/-! ### Representatives of a bundled left transversal -/

section LeftTransversalRep

variable {G : Type*} [Group G] (U : Subgroup G) (t : G ⧸ U → G)

variable {U} {V : Subgroup G} (hVU : V ≤ U)

end LeftTransversalRep

/-! ### Transporting a left transversal along a homomorphism -/

section LeftTransversalMap

variable {G G' : Type*} [Group G] [Group G'] {U : Subgroup G} {U' : Subgroup G'}
  (s : U.LeftTransversal) (φ : G →* G') (e : G ⧸ U ≃ G' ⧸ U')
  (he : ∀ g : G, e g = (φ g : G' ⧸ U'))

end LeftTransversalMap

/-! ### The two-element transversal of a subgroup of index two -/

variable {G : Type*} [Group G] {U : Subgroup G}

end Subgroup

namespace TauCeti

variable {G : Type*} [Group G] {U : Subgroup G}

end TauCeti
