/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.Algebra.Group.PowMonoidHom
public import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import Mathlib.GroupTheory.IndexNSmul
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.Constructions
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
When the image of a natural number `n` in a nonarchimedean local field `K` is nonzero, the
`n`-th powers in `Kˣ` contain an open deep-unit subgroup. This applies to every nonzero `n` in
mixed characteristic and to exponents prime to the characteristic in equal characteristic.
The resulting openness and closedness, and the criterion for a subgroup of finite exponent,
are used when passing from finite quotients of `Kˣ` to continuous characters.

The deep-unit power identity used here is `unitFiltration_le_range_powMonoidHom`; its proof
uses the binomial expansion and completeness of `K`.

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter V, §3.
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §5.
-/

public section

open IsNonarchimedeanLocalField

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The subgroup of `n`-th powers of a nonarchimedean local field is open whenever
`(n : K) ≠ 0`. -/
theorem isOpen_range_powMonoidHom {n : ℕ} (hn : (n : K) ≠ 0) :
    IsOpen ((powMonoidHom n : Kˣ →* Kˣ).range : Set Kˣ) := by
  have hle : unitFiltration K (natCastValuation K n hn + 1 + natCastValuation K n hn) ≤
      (powMonoidHom n : Kˣ →* Kˣ).range := unitFiltration_le_range_powMonoidHom hn
    (i := natCastValuation K n hn + 1) fun p hp hpK hpn =>
      natCastValuation_lt_sub_one_mul_of_lt_of_dvd hn
        (Nat.lt_succ_self _) hp hpK hpn
  exact Subgroup.isOpen_mono hle (isOpen_unitFiltration _)

end TauCeti
