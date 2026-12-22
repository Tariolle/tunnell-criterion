module

public import TauTrack.Dedekind.LocalFactor
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.Tactic
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.NumberTheory.LSeries.Dirichlet
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic


/-!
The ring homomorphism `bellHom`, `bell_prod`, `bell_moebius` (the Bell series of the Möbius
function is `1 − X`) and `eq_of_bell_eq` are in `TauTrack/CauchyDirichlet/Bell.lean`, over any
commutative ring. This file keeps the complex specialisations: Dirichlet characters and `ζ` as
arithmetic functions, their Bell series, and their `L`-series.
-/

@[expose] public section

open ArithmeticFunction PowerSeries

namespace TauTrack

/-! ## Characters as arithmetic functions -/

/-- A Dirichlet character as an arithmetic function. -/
noncomputable abbrev charAF {N : ℕ} (χ : DirichletCharacter ℂ N) : ArithmeticFunction ℂ :=
  toArithmeticFunction fun n => χ n

theorem bell_charAF {N : ℕ} (χ : DirichletCharacter ℂ N) {p : ℕ} (hp : p.Prime) :
    bell p (charAF χ) = geomSeries (χ p) := by
  ext k
  rw [coeff_bell]
  simp [geomSeries, toArithmeticFunction, hp.ne_zero]

theorem bell_zeta {p : ℕ} (hp : p.Prime) :
    bell p ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) = geomSeries 1 := by
  ext k
  rw [coeff_bell]
  simp [geomSeries, hp.ne_zero]

end TauTrack
