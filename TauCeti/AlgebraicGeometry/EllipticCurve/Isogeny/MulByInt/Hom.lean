/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Add
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.GenericPoint
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.MapsInfinity


/-!
`[n]` is built from the division polynomials, while the additive group of morphisms is built from
tautological points; this file says the two agree, so that results about the additive structure
apply to `[n]` and results about `[n]` are available additively.

Read additively, the degree of `[n]` says that the degree **scales quadratically**,
`deg (n • f) = n² · deg f`, for every morphism and not just for a multiplication: that is the
homogeneity half of the statement that the degree is a quadratic form on `Hom W₁ W₂`, the form
whose non-negativity gives the Hasse bound. The other half, that the associated pairing is
additive, is not proved here.

* `TauCeti.Isogeny.ofIsogeny_mulByIntIsogeny`: `[n] = n • id` in `Hom W W`.
* `TauCeti.Isogeny.Hom.degree_zsmul` and `TauCeti.Isogeny.Hom.degree_nsmul`:
  `deg (n • f) = n² · deg f`, the degree's homogeneity, for an integer and a natural scalar.

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4 for the identification
  of `[n]` with `n • id`, III.6 for the degree as a quadratic form, of which `Hom.degree_zsmul` is
  the homogeneity.
-/

public section

namespace TauCeti.Isogeny

open WeierstrassCurve.Affine

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)

/-- **`[n]` is `n` times the identity** in the additive group of morphisms. The division-polynomial
construction of `[n]` and the additive structure on `Hom` therefore describe the same map. -/
@[simp]
theorem ofIsogeny_mulByIntIsogeny [W.IsElliptic] {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    Hom.ofIsogeny (mulByIntIsogeny W hn) = n • Hom.id W := by
  refine Hom.ext_tautologicalPoint ?_
  simp [Hom.id_def, mulByIntIsogeny_pullback, tautologicalPoint_mulByIntPullback]

variable {W₁ W₂ : WeierstrassCurve.Affine F}

end TauCeti.Isogeny

end
