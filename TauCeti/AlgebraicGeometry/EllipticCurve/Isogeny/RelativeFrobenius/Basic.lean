/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GeneratedByY
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PowerTower
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.RelativeFrobenius
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Separability


/-!
When `p > 1` (equivalently, when `F` has positive characteristic), raising to the `p`-th power is a
ring endomorphism of `F` but not an `F`-algebra map, so it does not turn a Weierstrass curve into an
endomorphism of itself unless `F` is a prime field. When `p = 1`, the characteristic-zero case, this
map is the identity. In either case it gives a map to the **Frobenius twist** `W⁽ᵖ⁾`, whose
`a`-invariants are the `p`-th powers of those of `W`: Mathlib's
`W.map (frobenius F p)`, with `WeierstrassCurve.map_a₁` and its siblings for the coefficient
description and `WeierstrassCurve.map_map` for iteration. The **relative Frobenius**
`F_{W/F} : W → W⁽ᵖ⁾` is then an honest `F`-morphism, the one that reads `(x, y) ↦ (xᵖ, yᵖ)` on
points.

Contravariantly, that is the `F`-algebra map out of the coordinate ring of the twist sending the
two coordinates of `W⁽ᵖ⁾` to the `p`-th powers of the coordinates of `W`. It is well defined
because the Weierstrass polynomial of the twist is the image of that of `W` under the coefficient
Frobenius, so substituting `p`-th powers into it produces the `p`-th power of the Weierstrass
polynomial of `W`, which vanishes on the coordinate ring. The resulting map lands in
`W.CoordinateRing`, not merely in `W.FunctionField`: relative Frobenius is a morphism of affine
curves.

Over a finite field the `q`-power map is already an `F`-algebra map, and
`TauCeti.Isogeny.frobeniusIsogeny` is the resulting self-isogeny. The construction here is the
one that survives over an arbitrary — in particular imperfect — base, at the cost of a moving
target.

That coordinate-ring map is an input from `Affine/RelativeFrobenius.lean`, which declares it as
`CoordinateRing.relativeFrobenius` together with its factorisation `relativeFrobenius_comp_map` of
the `p`-power map of `W.CoordinateRing` into Mathlib's semilinear base-change map followed by an
`F`-linear one; the pointedness of the isogeny below and its pure inseparability are both read off
that factorisation.

* `TauCeti.Isogeny.relativeFrobeniusPullback`: the coordinate-ring map read into
  `W.FunctionField`, a `TauCeti.CoordinatePullback`.
* `TauCeti.Isogeny.relativeFrobeniusIsogeny`: the relative Frobenius isogeny
  `W → W.map (frobenius F p)`.
* `TauCeti.Isogeny.iterateRelativeFrobeniusIsogeny`: the `n`-fold relative Frobenius
  `W → W.map (iterateFrobenius F p n)`.

* `TauCeti.Isogeny.isPurelyInseparable_relativeFrobeniusIsogeny`: the relative Frobenius is
  purely inseparable (Silverman II.2.11(b)); every element of `F(W)` has its `p`-th power in the
  pulled-back copy of `F(W⁽ᵖ⁾)`.
* `TauCeti.Isogeny.degree_relativeFrobeniusIsogeny`: its degree is `p` (Silverman II.2.11(c)),
  with `TauCeti.Isogeny.separableDegree_relativeFrobeniusIsogeny` and
  `TauCeti.Isogeny.inseparableDegree_relativeFrobeniusIsogeny` splitting that as `1 · p`.
* `TauCeti.Isogeny.degree_iterateRelativeFrobeniusIsogeny`: the `n`-fold iterate has degree
  `p ^ n` and is purely inseparable.
* `TauCeti.Isogeny.fieldPullback_iterateRelativeFrobeniusIsogeny_map` and
  `TauCeti.Isogeny.fieldPullback_relativeFrobeniusIsogeny_map`: coefficient Frobenius followed
  by the relative pullback is the power map on the whole function field.
* `TauCeti.Isogeny.fieldRange_relativeFrobeniusIsogeny` and
  `TauCeti.Isogeny.fieldRange_iterateRelativeFrobeniusIsogeny`: the pulled-back copy of
  `F(W⁽ᵖ⁾)` is `F(F(W)ᵖ)`, the subfield generated over the constants by the `p`-th powers, and
  likewise with `p ^ n` for the iterate; with `fieldRange_relativeFrobeniusIsogeny_le_iff` and
  `fieldRange_iterateRelativeFrobeniusIsogeny_le_iff` as the universal properties,
  `fieldRange_iterateRelativeFrobeniusIsogeny_antitone` for the resulting tower, and
  `fieldPullback_relativeFrobeniusIsogeny_genericX`,
  `fieldPullback_relativeFrobeniusIsogeny_genericY` and their iterates for the values at the
  generic point.

The degree is the shared tower comparison
`WeierstrassCurve.Affine.finrank_fieldRange_of_apply_X_eq_pow`, applied to the pullback: over the
copy of `F(xᵖ)` inside `F(W)`, that copy sits below `F(x)` with relative degree `p` and below the
pulled-back `F(W⁽ᵖ⁾)` with relative degree `2`, while `[F(W) : F(x)] = 2`. The finite-field
`WeierstrassCurve.Affine.finrank_fieldRange_frobeniusAlgHom` is the same lemma applied to the
`q`-power map. Likewise the pulled-back function field is the shared
`WeierstrassCurve.Affine.fieldRange_eq_adjoin_range_pow`, applied to the one-step and the iterated
pullback at their values `xᵖ`, `yᵖ` and `x ^ (p ^ n)`, `y ^ (p ^ n)` at the generic point.

No result here needs `W` to be elliptic, matching the isogeny API it extends; Mathlib's
`WeierstrassCurve.instIsEllipticMap` supplies `(W.map (frobenius F p)).IsElliptic` for a consumer
that does want it.

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.2.11, whose N.B. is the
  reason this file exists: over an imperfect `F`, parts (b) and (c) (pure inseparability and
  degree `p`) survive unchanged, but part (a), the identification `φ* F(W⁽ᵖ⁾) = F(W)ᵖ`, does not:
  the pulled-back copy also contains the constants, which need not be `p`-th powers. The form
  valid over every base is `φ* F(W⁽ᵖ⁾) = F(F(W)ᵖ)`, proved here as
  `TauCeti.Isogeny.fieldRange_relativeFrobeniusIsogeny`; the containment
  `F(W)ᵖ ⊆ φ* F(W⁽ᵖ⁾)` (`TauCeti.Isogeny.pow_mem_fieldRange_relativeFrobeniusIsogeny`) is all
  pure inseparability needs. Over a finite, hence perfect, base there is no gap, and
  `Isogeny/Frobenius/Basic.lean` identifies the pullback with the `q`-power map outright
  (`fieldPullback_frobeniusIsogeny`).

Not a port. The external sources this library draws on build only the **absolute** `q`-power
Frobenius of a curve over a finite field (AINTLIB's `HasseWeil/FrobeniusIsogeny.lean`, already
migrated as `TauCeti.Isogeny.frobeniusIsogeny` and
`WeierstrassCurve.Affine.finrank_fieldRange_frobeniusAlgHom`); the relative Frobenius over
an arbitrary base, and the twist it maps to, appear in none of them.
The degree computation reuses the migrated tower argument of
`TauCeti/AlgebraicGeometry/EllipticCurve/Affine/FunctionField/PowerTower.lean`, which carries the
AINTLIB credit for it, and whose `ratFuncAdjoinXPowRange` API rests on
`TauCeti.RatFunc.finrank_adjoin_X_pow` from `TauCeti/FieldTheory/RatFunc/PowerTower.lean`.
-/

public section

open Polynomial WeierstrassCurve

namespace TauCeti

open _root_.WeierstrassCurve.Affine

namespace Isogeny

/-! ### The relative Frobenius isogeny -/

variable {F : Type*} [Field F] (p : ℕ) [ExpChar F p] (W : WeierstrassCurve.Affine F)

/-- **The relative Frobenius pullback**: `CoordinateRing.relativeFrobenius` read into the
function field of `W`. -/
noncomputable def relativeFrobeniusPullback :
    CoordinatePullback W (W.map (frobenius F p)) :=
  (IsScalarTower.toAlgHom F W.CoordinateRing W.FunctionField).comp
    (CoordinateRing.relativeFrobenius p W)

/-! ### The degree -/

section Degree

end Degree

/-! ### The image of the pullback -/

/-! ### Iterated relative Frobenius -/

/-- **The iterated relative Frobenius pullback.** It reads the coordinate-ring map
`CoordinateRing.iterateRelativeFrobenius` into `W.FunctionField`. -/
noncomputable def iterateRelativeFrobeniusPullback (n : ℕ) :
    CoordinatePullback W (W.map (iterateFrobenius F p n)) :=
  (IsScalarTower.toAlgHom F W.CoordinateRing W.FunctionField).comp
    (CoordinateRing.iterateRelativeFrobenius p W n)

/-- The iterated relative Frobenius pullback is the coordinate-ring map followed by the
canonical embedding into the function field. -/
@[simp]
theorem iterateRelativeFrobeniusPullback_apply (n : ℕ)
    (z : (W.map (iterateFrobenius F p n)).CoordinateRing) :
    iterateRelativeFrobeniusPullback p W n z =
      algebraMap W.CoordinateRing W.FunctionField
        (CoordinateRing.iterateRelativeFrobenius p W n z) := by
  rw [iterateRelativeFrobeniusPullback, AlgHom.comp_apply,
    IsScalarTower.toAlgHom_apply]

/-- **The iterated relative Frobenius maps infinity to infinity.** Every element of
`W.CoordinateRing` has its `p ^ n`-th power in the pulled-back coordinate ring and is therefore
integral over that ring. -/
theorem mapsInfinity_iterateRelativeFrobeniusPullback (n : ℕ) :
    (iterateRelativeFrobeniusPullback p W n).MapsInfinity := by
  refine CoordinatePullback.mapsInfinity_of_pow (iterateRelativeFrobeniusPullback p W n)
    (expChar_pow_pos F p n) fun z ↦ ?_
  exact ⟨_root_.WeierstrassCurve.Affine.CoordinateRing.map W
    (iterateFrobenius F p n) z, by
      rw [iterateRelativeFrobeniusPullback_apply,
        CoordinateRing.iterateRelativeFrobenius_map, map_pow]⟩

/-- **The `n`-fold relative Frobenius isogeny**
`W → W.map (iterateFrobenius F p n)`. -/
noncomputable def iterateRelativeFrobeniusIsogeny (n : ℕ) :
    Isogeny W (W.map (iterateFrobenius F p n)) where
  pullback := iterateRelativeFrobeniusPullback p W n
  mapsInfinity := mapsInfinity_iterateRelativeFrobeniusPullback p W n

/-- The iterated relative Frobenius isogeny's pullback is
`iterateRelativeFrobeniusPullback`. -/
@[simp]
theorem iterateRelativeFrobeniusIsogeny_pullback (n : ℕ) :
    (iterateRelativeFrobeniusIsogeny p W n).pullback =
      iterateRelativeFrobeniusPullback p W n := (rfl)

/-- The function-field pullback of a base-changed coordinate function is its
`p ^ n`-th power. -/
theorem fieldPullback_iterateRelativeFrobeniusIsogeny_coordinateRingMap (n : ℕ)
    (z : W.CoordinateRing) :
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback
        (algebraMap (W.map (iterateFrobenius F p n)).CoordinateRing
          (W.map (iterateFrobenius F p n)).FunctionField
          (_root_.WeierstrassCurve.Affine.CoordinateRing.map W
            (iterateFrobenius F p n) z)) =
      algebraMap W.CoordinateRing W.FunctionField z ^ p ^ n := by
  rw [Isogeny.fieldPullback_algebraMap, iterateRelativeFrobeniusIsogeny_pullback,
    iterateRelativeFrobeniusPullback_apply,
    CoordinateRing.iterateRelativeFrobenius_map, map_pow]

/-- **Every `p ^ n`-th power in `F(W)` lies in the pulled-back function field of the `n`-th
Frobenius twist.** -/
theorem pow_mem_fieldRange_iterateRelativeFrobeniusIsogeny (n : ℕ)
    (z : W.FunctionField) :
    z ^ p ^ n ∈ (iterateRelativeFrobeniusIsogeny p W n).fieldPullback.fieldRange := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := W.CoordinateRing) z
  rw [div_pow]
  exact div_mem
    ⟨_, fieldPullback_iterateRelativeFrobeniusIsogeny_coordinateRingMap p W n a⟩
    ⟨_, fieldPullback_iterateRelativeFrobeniusIsogeny_coordinateRingMap p W n b⟩

/-- **Every iterated relative Frobenius is purely inseparable.** -/
instance isPurelyInseparable_iterateRelativeFrobeniusIsogeny (n : ℕ) :
    IsPurelyInseparable
      (iterateRelativeFrobeniusIsogeny p W n).fieldPullback.fieldRange W.FunctionField := by
  rw [isPurelyInseparable_iff_pow_mem _ p]
  exact fun z ↦ ⟨n, by
    simpa using pow_mem_fieldRange_iterateRelativeFrobeniusIsogeny p W n z⟩

/-- The iterated relative Frobenius pullback sends the affine coordinate of the twist to
`x ^ (p ^ n)`. -/
@[simp]
theorem fieldPullback_iterateRelativeFrobeniusIsogeny_X (n : ℕ) :
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback
        (algebraMap F[X] (W.map (iterateFrobenius F p n)).FunctionField X) =
      algebraMap F[X] W.FunctionField X ^ p ^ n := by
  rw [IsScalarTower.algebraMap_apply F[X]
      (W.map (iterateFrobenius F p n)).CoordinateRing
      (W.map (iterateFrobenius F p n)).FunctionField,
    Isogeny.fieldPullback_algebraMap]
  simp [IsScalarTower.algebraMap_apply F[X] W.CoordinateRing]

/-- **The `n`-fold relative Frobenius has degree `p ^ n`.** -/
@[simp]
theorem degree_iterateRelativeFrobeniusIsogeny (n : ℕ) :
    (iterateRelativeFrobeniusIsogeny p W n).degree = p ^ n := by
  rw [Isogeny.degree_def]
  exact _root_.WeierstrassCurve.Affine.finrank_fieldRange_of_apply_X_eq_pow W _
    (fieldPullback_iterateRelativeFrobeniusIsogeny_X p W n)

/-- **The iterated relative Frobenius pullback sends the generic `x`-coordinate of the twist to
`x ^ (p ^ n)`.** -/
@[simp]
theorem fieldPullback_iterateRelativeFrobeniusIsogeny_genericX (n : ℕ) :
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback
        (W.map (iterateFrobenius F p n)).genericX =
      W.genericX ^ p ^ n := by
  rw [genericX_eq_algebraMap, genericX_eq_algebraMap,
    fieldPullback_iterateRelativeFrobeniusIsogeny_X]

/-- **The iterated relative Frobenius pullback sends the generic `y`-coordinate of the twist to
`y ^ (p ^ n)`.** -/
@[simp]
theorem fieldPullback_iterateRelativeFrobeniusIsogeny_genericY (n : ℕ) :
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback
        (W.map (iterateFrobenius F p n)).genericY =
      W.genericY ^ p ^ n := by
  -- `y` is the class of the root adjoined by the Weierstrass polynomial
  rw [genericY_def, genericY_def, AdjoinRoot.mk_X, AdjoinRoot.mk_X, ← CoordinateRing.map_root,
    fieldPullback_iterateRelativeFrobeniusIsogeny_coordinateRingMap]

/-- **The pulled-back copy of `F(W⁽ᵖⁿ⁾)` is `F(F(W)^(pⁿ))`**, the subfield generated over the
constants by the `p ^ n`-th powers: the iterate of `fieldRange_relativeFrobeniusIsogeny`, read
off `WeierstrassCurve.Affine.fieldRange_eq_adjoin_range_pow` in the same way. -/
theorem fieldRange_iterateRelativeFrobeniusIsogeny (n : ℕ) :
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback.fieldRange =
      IntermediateField.adjoin F (Set.range fun z : W.FunctionField ↦ z ^ p ^ n) :=
  fieldRange_eq_adjoin_range_pow W _
    (fieldPullback_iterateRelativeFrobeniusIsogeny_genericX p W n)
    (fieldPullback_iterateRelativeFrobeniusIsogeny_genericY p W n)
    (pow_mem_fieldRange_iterateRelativeFrobeniusIsogeny p W n)

/-- **The universal property of the pulled-back `F(W⁽ᵖⁿ⁾)`**: it lies inside an intermediate
field exactly when every `p ^ n`-th power does. -/
@[simp]
theorem fieldRange_iterateRelativeFrobeniusIsogeny_le_iff (n : ℕ)
    {N : IntermediateField F W.FunctionField} :
    (iterateRelativeFrobeniusIsogeny p W n).fieldPullback.fieldRange ≤ N ↔
      ∀ z : W.FunctionField, z ^ p ^ n ∈ N := by
  simp only [fieldRange_iterateRelativeFrobeniusIsogeny, IntermediateField.adjoin_le_iff,
    Set.range_subset_iff, SetLike.mem_coe]

/-- **The pulled-back copies of the twists decrease along the Frobenius tower**: for `m ≤ n`, the
pulled-back `F(W⁽ᵖⁿ⁾)` lies inside the pulled-back `F(W⁽ᵖᵐ⁾)`, as every `p ^ n`-th power is a
`p ^ m`-th power. -/
theorem fieldRange_iterateRelativeFrobeniusIsogeny_antitone :
    Antitone fun n ↦ (iterateRelativeFrobeniusIsogeny p W n).fieldPullback.fieldRange := by
  intro m n h
  rw [fieldRange_iterateRelativeFrobeniusIsogeny_le_iff]
  intro z
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_mul]
  exact pow_mem (pow_mem_fieldRange_iterateRelativeFrobeniusIsogeny p W m z) _

end Isogeny

end TauCeti

end
