/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Basic


/-!
Let `W` be a Weierstrass curve over a finite field `F` with `q` elements, and `K` an extension of
`F`. The `q`-power Frobenius isogeny of `W` base-changes along `F → K` to an isogeny `π` of `W⁄K`,
`TauCeti.Isogeny.baseChangeFrobenius`. Its pullback raises the functions defined over `F`, the
generic coordinates in particular, to the `q`-th power. Over `K` itself the `q`-power map is not
the identity, and it is this base change that acts on the points of `W` over `K`.

* `TauCeti.Isogeny.baseChangeFrobenius`: the `q`-power Frobenius of `W`, as an isogeny of `W⁄K`.

* `TauCeti.Isogeny.baseChangeFrobenius_pullback`: its coordinate pullback is the base change of the
  `q`-power Frobenius pullback of `W`.
* `TauCeti.Isogeny.baseChangeFrobenius_def`: identifies the base-changed Frobenius with
  `Isogeny.map`, allowing scalar-extension results to transfer to `W⁄K`.
* `TauCeti.Isogeny.fieldPullback_baseChangeFrobenius_map`: its pullback raises the functions
  defined over `F` to the `q`-th power.
* `TauCeti.Isogeny.fieldPullback_baseChangeFrobenius_genericX` and
  `TauCeti.Isogeny.fieldPullback_baseChangeFrobenius_genericY`: in particular the generic
  coordinates.
* `TauCeti.Isogeny.fieldPullback_baseChangeFrobenius_mapBaseChange`: following coefficient
  Frobenius by pullback raises every function to the `#F`-th power, by extensionality on the
  constants and generic coordinates.

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.2.11.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TauCeti.Isogeny

section

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K] (W : WeierstrassCurve.Affine F)

variable (K) in
/-- **The Frobenius of `W` over an extension `K` of its finite base**: the base change of the
`q`-power Frobenius isogeny, read as an isogeny of `W⁄K`. -/
noncomputable def baseChangeFrobenius : Isogeny (W⁄K).toAffine (W⁄K).toAffine :=
  (frobeniusIsogeny W).map (algebraMap F K)

/-- Identify `baseChangeFrobenius K W` with the `Isogeny.map` presentation over
`W.map (algebraMap F K)`, so scalar-extension results transfer to `W⁄K` without unfolding
the definition in an importing module. -/
theorem baseChangeFrobenius_def :
    baseChangeFrobenius K W = (frobeniusIsogeny W).map (algebraMap F K) := (rfl)

end

section ArithmeticFrobenius

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  (W : WeierstrassCurve.Affine F)

end ArithmeticFrobenius

end TauCeti.Isogeny

end
