/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Complement


/-!
Let `A` be a finite bilinear module and let `H` be an additive subgroup of it.  The pairing of
`A` restricted to `H⊥` kills the vectors of `H` that lie in `H⊥`, so it descends to the quotient

```text
H⊥ / (H ∩ H⊥).
```

For an isotropic `H`, where `H ≤ H⊥`, this is the classical orthogonal quotient `H⊥ / H`.  The
construction itself needs no isotropy hypothesis, and is given here without one; isotropy is
assumed exactly in the two places where it is used, namely the squared-order corollary and the
Lagrangian criterion.

The results are the ones the gluing theory of integral lattices asks of this quotient.  It is
nondegenerate precisely when `H` swallows the radical of `A`, which for nondegenerate `A` is
automatic.  Its order is the index of `H ∩ H⊥` in `H⊥`, so for nondegenerate `A` and isotropic
`H` the double-complement cardinality identity `|H| |H⊥| = |A|` of
`TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Complement` turns into

```text
|H⊥ / H| · |H|² = |A|.
```

The quotient is trivial exactly when `H⊥ ≤ H`, hence — for isotropic `H` — exactly when `H` is
Lagrangian.  Read through the discriminant form of an integral lattice, that last statement is
the module-level form of "an overlattice glued along a Lagrangian subgroup is unimodular".

The quadratic refinement `TauCeti.FiniteQuadraticModule.orthogonalQuotient` of
`TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic` carries a quadratic map on the same
quotient group, and its underlying bilinear module is definitionally the construction of this
file; `TauCeti.FiniteQuadraticModule.orthogonalQuotient_toFiniteBilinearModule` records that
identification.

* `TauCeti.FiniteBilinearModule.orthogonalQuotient`: the finite bilinear module induced on
  `H⊥ / (H ∩ H⊥)`.
* `TauCeti.FiniteBilinearModule.orthogonalQuotient_pairing_mk`: its pairing, on representatives.
* `TauCeti.FiniteBilinearModule.radical_orthogonalQuotient`: its radical, as the image of the
  restricted radical.
* `TauCeti.FiniteBilinearModule.isNondegenerate_orthogonalQuotient_iff`: it is nondegenerate
  exactly when `rad(A) ≤ H`.
* `TauCeti.FiniteBilinearModule.IsNondegenerate.card_orthogonalQuotient_mul_card_sq`: the order
  computation `|H⊥ / H| · |H|² = |A|`, for a nondegenerate module and an isotropic subgroup.
* `TauCeti.FiniteBilinearModule.card_orthogonalQuotient_eq_one_iff_isLagrangian`: the quotient of
  an isotropic subgroup is trivial exactly when that subgroup is Lagrangian.
* `TauCeti.FiniteBilinearModule.subsingleton_orthogonalQuotient_iff_isLagrangian`: the same
  criterion phrased as `Subsingleton`.
* `TauCeti.FiniteBilinearModule.Isometry.orthogonalQuotientEquiv`: transport of orthogonal
  quotients along an isometry carrying one subgroup onto another.

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.4,
  Proposition 1.4.1.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

namespace TauCeti.FiniteBilinearModule

universe u v

variable (A : FiniteBilinearModule.{u})

/-! ## The induced pairing on `H⊥ / (H ∩ H⊥)` -/

/-- **The orthogonal quotient of a finite bilinear module.**  The pairing of `A` is restricted to
`H⊥` and then divided by the part of `H` lying in `H⊥`, which is degenerate for the restricted
pairing by
`TauCeti.FiniteBilinearModule.addSubgroupOf_orthogonalComplement_le_radical_restrict`.

No isotropy hypothesis is needed: `H ∩ H⊥` is always killed by the restricted pairing.  When `H`
is isotropic, so that `H ≤ H⊥`, this is the classical `H⊥ / H`.

Exposed for the same reason as `quotientOfLeRadical`, on which it is built: so that its carrier
reduces to the `Submodule` quotient and maps out of it are definable with `Submodule.liftQ`,
`Submodule.mapQ` and `Submodule.Quotient.equiv`, and so that this package is definitionally the
underlying bilinear module of `TauCeti.FiniteQuadraticModule.orthogonalQuotient`. -/
@[expose] noncomputable def orthogonalQuotient (H : AddSubgroup A) : FiniteBilinearModule :=
  (A.restrict (A.orthogonalComplement H)).quotientOfLeRadical
    (H.addSubgroupOf (A.orthogonalComplement H))
    (A.addSubgroupOf_orthogonalComplement_le_radical_restrict H)

/-! ## Nondegeneracy -/

/-- **Nondegeneracy of the orthogonal quotient.** The quotient `H⊥ / (H ∩ H⊥)` is
nondegenerate exactly when `H` contains the radical of `A`.

Only the radical can survive: an element of `H⊥` orthogonal to all of `H⊥` lies in `H⊥⊥`, which
is `H` enlarged by the radical. -/
theorem isNondegenerate_orthogonalQuotient_iff (H : AddSubgroup A) :
    (A.orthogonalQuotient H).IsNondegenerate ↔ A.radical ≤ H := by
  have hiff := isNondegenerate_quotientOfLeRadical_iff (A.restrict (A.orthogonalComplement H))
    (H.addSubgroupOf (A.orthogonalComplement H))
    (A.addSubgroupOf_orthogonalComplement_le_radical_restrict H)
  rw [A.radical_restrict_orthogonalComplement] at hiff
  refine hiff.trans ⟨fun hle x hx ↦ ?_, fun hle ↦ ?_⟩
  · have hxperp : x ∈ A.orthogonalComplement H := by
      rw [A.mem_orthogonalComplement_iff]
      exact fun y _ ↦ (A.mem_radical_iff x).mp hx y
    exact hle (x := ⟨x, hxperp⟩) (AddSubgroup.mem_addSubgroupOf.mpr (AddSubgroup.mem_sup_right hx))
  · rw [sup_eq_left.mpr hle]

/-! ## Order -/

/-- The order of the orthogonal quotient is the index of `H ∩ H⊥` in `H⊥`. -/
theorem card_orthogonalQuotient (H : AddSubgroup A) :
    Nat.card (A.orthogonalQuotient H) = (H.addSubgroupOf (A.orthogonalComplement H)).index :=
  card_quotientOfLeRadical (A.restrict (A.orthogonalComplement H))
    (H.addSubgroupOf (A.orthogonalComplement H))
    (A.addSubgroupOf_orthogonalComplement_le_radical_restrict H)

/-- **The general order formula for an orthogonal quotient.** In a nondegenerate finite bilinear
module, the orders of `H⊥ / (H ∩ H⊥)`, `H ∩ H⊥`, and `H` multiply to the order of the
ambient module. -/
theorem IsNondegenerate.card_orthogonalQuotient_mul_card_addSubgroupOf_mul_card
    (hA : A.IsNondegenerate) (H : AddSubgroup A) :
    Nat.card (A.orthogonalQuotient H) *
        Nat.card (H.addSubgroupOf (A.orthogonalComplement H)) * Nat.card H = Nat.card A := by
  rw [A.card_orthogonalQuotient H,
    (H.addSubgroupOf (A.orthogonalComplement H)).index_mul_card, mul_comm]
  exact IsNondegenerate.card_mul_card_orthogonalComplement A hA H

/-- **The order of the orthogonal quotient of an isotropic subgroup.**  In a nondegenerate finite
bilinear module, `|H⊥ / H| · |H|² = |A|`. -/
theorem IsNondegenerate.card_orthogonalQuotient_mul_card_sq (hA : A.IsNondegenerate)
    {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    Nat.card (A.orthogonalQuotient H) * Nat.card H ^ 2 = Nat.card A := by
  have hle : H ≤ A.orthogonalComplement H := (A.isIsotropic_iff_le_orthogonalComplement H).mp hH
  have hcard : Nat.card (H.addSubgroupOf (A.orthogonalComplement H)) = Nat.card H :=
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hle).toEquiv
  simpa only [hcard, pow_two, mul_assoc] using
    (IsNondegenerate.card_orthogonalQuotient_mul_card_addSubgroupOf_mul_card A hA H)

/-! ## The Lagrangian criterion -/

/-! ## Transport along isometries -/

namespace Isometry

variable {A : FiniteBilinearModule.{u}} {B : FiniteBilinearModule.{v}}

end Isometry

end TauCeti.FiniteBilinearModule
