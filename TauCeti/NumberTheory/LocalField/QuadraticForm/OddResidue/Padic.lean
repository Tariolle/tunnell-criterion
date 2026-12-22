/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.NatCastValuation
public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.NumberTheory.HilbertSymbol.Basic
public import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.Algebra.Group.PowMonoidHom
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.Valuation.ValuativeRel.Basic
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import TauCeti.Algebra.Group.ElementaryTwoQuotient.Basic
public import TauCeti.FieldTheory.SquareClassGroup.Multiplicative
public import TauCeti.NumberTheory.LocalField.RamificationIndex
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.HilbertSymbol.NormSubgroup
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.PGroup
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Irreducible
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Subpath
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Sets.Closeds
import Mathlib.Topology.Sets.Opens
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.TopologicallyNilpotent
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.RingTheory.Henselian.BinaryForm
import TauCeti.NumberTheory.LocalField.Henselian
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.CategoryTheory.SingleObj
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic


/-!
Let `p` be an odd prime. The prime `p` is a uniformizer of `ℚ_p` and the residue field of `ℚ_p`
is `𝔽_p`, so the odd-residue formulas for the Hilbert symbol become formulas in terms of
residues modulo `p`.

* The residue sign of a unit `u` of `ℤ_p` is the quadratic character `(u / p)` of its reduction
  modulo `p`. Hence the odd-residue formula `TauCeti.hilbertSymbol_oddResidue_formula`, read at
  the uniformizer `p`, is Serre's closed formula: for `a = p ^ α u` and `b = p ^ β v` with `u, v`
  units of `ℤ_p`, `(a, b)_p = (-1) ^ (α β (p - 1)/2) · (u / p) ^ β · (v / p) ^ α`. Every element
  of `ℚ_pˣ` has this form, so the formula computes the symbol on all of `ℚ_pˣ`; for integers it
  reads in Legendre symbols.
* Two integers prime to `p` are units of `ℤ_p`, and their symbol is `1`.
* For an integer `n` prime to `p`, the symbol `(n, p)_p` is the Legendre symbol `(n / p)`: it is `1`
  exactly when `n` is a square modulo `p`. Together with the dyadic value
  `TauCeti.hilbertSymbol_natCast_natCast_padicTwo`, these are the local factors of the product
  formula behind quadratic reciprocity. As the symbol of a unit with the uniformizer detects
  squares, such an `n` is a square in `ℚ_p` exactly when it is a square modulo `p`.
* For `p ≡ 3 (mod 4)` the unit `-1` has nonsquare residue in `𝔽_p`, so `(-1, p)_p = -1`: the
  prime `p` is not of the form `x² + y²` in `ℚ_p`. Equivalently, by
  `TauCeti.hilbertSymbol_eq_one_iff_not_anisotropic_weightedSumSquares`, the ternary form
  `⟨1, 1, -p⟩` is anisotropic over `ℚ_p`. For `p = 3` this is the local obstruction carried by
  the form `⟨1, 1, -3⟩` over `ℚ`, which is isotropic over `ℝ` but anisotropic over `ℚ_3`.

* `Units.oddResidueSign_map_integerRingEquiv_symm_eq_quadraticChar`: the residue sign of a unit
  of `ℤ_p` is the quadratic character of its reduction modulo `p`.
* `TauCeti.Padic.hilbertSymbol_formula_of_ne_two`: Serre's formula for the Hilbert symbol over
  `ℚ_p`.
* `TauCeti.Padic.coe_hilbertSymbol_pow_mul_intCast_pow_mul_intCast`: the same formula for
  `p ^ α m` and `p ^ β n` with integers `m, n` prime to `p`, in Legendre symbols.
* `TauCeti.Padic.hilbertSymbol_intCast_intCast_eq_one`: `(m, n)_p = 1` for integers `m, n` prime
  to `p`.
* `TauCeti.Padic.hilbertSymbol_intCast_self_eq_legendreSym`: `(n, p)_p = (n / p)` for an integer
  `n` prime to `p`.
* `TauCeti.Padic.isSquare_intCast_iff_legendreSym_eq_one`: an integer prime to `p` is a square in
  `ℚ_p` exactly when it is a square modulo `p`.
* `Padic.hilbertSymbol_neg_one_eq_neg_one_of_mod_four_eq_three`: `(-1, p)_p = -1` when
  `p ≡ 3 (mod 4)`.

* J.-P. Serre, *A Course in Arithmetic*, Chapter III, §1, Theorem 1.
-/

public section

open TauCeti ValuativeRel IsLocalRing

namespace Units

variable {p : ℕ} [Fact p.Prime]


end Units

namespace TauCeti.Padic

variable (p : ℕ) [Fact p.Prime]

end TauCeti.Padic

namespace Padic

variable (p : ℕ) [Fact p.Prime]

end Padic
