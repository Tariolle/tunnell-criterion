/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Nebentypus
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.BoundedAtCusp
public import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Algebra.Module.ZLattice.Determinant
public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Algebra.Module.ZLattice.Shell
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Topology.Algebra.Group.Subgroup
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Topology.Maps.Strict.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
public import TauCeti.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.HahnSeries.PowerSeries
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Data.PNat.Prime
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.PNat.Defs
public import Mathlib.Order.Hom.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.RingTheory.HahnSeries.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Order.Filter.Finite
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cusp
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Functoriality
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Inversion
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.QExpansion
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
public import TauCeti.NumberTheory.ModularForms.TrivialNebentypus
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Character
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.PositiveOdd.Slash
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.NumberTheory.LSeries.Dirichlet
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.QExpansion
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic


/-!
For an even full lattice `L` of rank `2k` and level `N`, its theta series is a modular form
of weight `k` on `Γ₁(N)` with quadratic nebentypus `ZLattice.IsEven.nebentypus`. This file
extends the evaluated Gauss-sum transformation law to every matrix of `Γ₀(N)` and bundles the
result as `ZLattice.thetaFormOfLevel`. Membership in `TauCeti.modFormCharSpace` records the
nebentypus in the diamond-eigenspace convention, without introducing a new type of modular form,
and `ZLattice.mcast_thetaFormOfLevel_mem_modFormCharSpace` transports this membership across a
computed level `level L = N` to any Dirichlet character modulo `N` agreeing on units with the
Kronecker symbol of `signedDiscr L`.

Because `thetaFormOfLevel` is nonzero, its nebentypus in `TauCeti.modFormCharSpace` is uniquely
determined. In particular, `Θ_L` is slash-invariant in weight `k` under all of `Γ₀(level L)` if
and only if its nebentypus is trivial — equivalently, when `signedDiscr L` is a square
(`ZLattice.IsEven.nebentypus_eq_one_iff_isSquare`). In that case
`TauCeti.modFormCharSpaceOneEquiv` descends `thetaFormOfLevel` from `Γ₁(level L)` to a modular
form `ZLattice.thetaFormGamma0` on the bare congruence subgroup `Γ₀(level L)`.

The reduction to matrices with positive lower-left and positive odd upper-left entries uses
translation invariance and the character parity `χ(-1) = (-1)^k`. Holomorphy and boundedness
at all rational cusps are supplied by the analytic theory of theta series. The coefficients
are the representation numbers of `L`; when `L` is unimodular both bundled constructions agree with
the level-one theta form, viewed on the smaller subgroup. Because its constant term at `∞` is
`1`, the theta form is never a cusp form, and every diamond operator `⟨d⟩` acts on it by the
scalar `χ_L(d)`.

* `ZLattice.thetaFormOfLevel`: the theta series of an even full lattice `L` of rank `2k`, as a
  weight-`k` modular form on `Γ₁(level L)`.
* `ZLattice.thetaFormGamma0`: when `hL.nebentypus ℂ _ = 1`, the descent of `thetaFormOfLevel`
  to a weight-`k` modular form on `Γ₀(level L)` via `TauCeti.modFormCharSpaceOneEquiv`.

* `ZLattice.IsEven.thetaSeries_slash_of_mem_Gamma0`,
  `ZLattice.IsEven.thetaSeries_slash_eq_kroneckerSym_smul_of_mem_Gamma0`: the Hecke–Schoeneberg
  transformation law on `Γ₀(level L)` in nebentypus and Kronecker-symbol form.
* `ZLattice.thetaFormOfLevel_mem_modFormCharSpace`,
  `ZLattice.thetaFormOfLevel_mem_modFormCharSpace_iff`,
  `ZLattice.thetaFormOfLevel_mem_modFormCharSpace_equivToUnitHom_iff`,
  `ZLattice.thetaFormOfLevel_mem_modFormCharSpace_one_iff`,
  `ZLattice.mcast_thetaFormOfLevel_mem_modFormCharSpace`: membership of `thetaFormOfLevel` (and
  its cast along `level L = N`) in `TauCeti.modFormCharSpace`, and uniqueness of its nebentypus.
* `ZLattice.diamondOp_thetaFormOfLevel`, `ZLattice.diamondOpNat_thetaFormOfLevel`: diamond-operator
  action on `thetaFormOfLevel`.
* `ZLattice.IsEven.forall_thetaSeries_slash_eq_self_iff_nebentypus_eq_one`,
  `ZLattice.IsEven.thetaSeries_slash_of_mem_Gamma0_of_nebentypus_eq_one`,
  `ZLattice.IsEven.thetaSeries_slash_of_mem_Gamma0_of_isSquare`: `Θ_L` is `Γ₀(level L)`-invariant
  in weight `k` if and only if `χ_L = 1` (in particular when `signedDiscr L` is a square).
* `ZLattice.coe_thetaFormGamma0`, `ZLattice.restrict_thetaFormGamma0`,
  `ZLattice.modFormCharSpaceOneEquiv_symm_thetaFormGamma0`,
  `ZLattice.qExpansion_thetaFormGamma0_coeff`, `ZLattice.thetaFormGamma0_ne_zero`,
  `ZLattice.not_isCuspForm_thetaFormGamma0`, `ZLattice.thetaFormGamma0_eq_restrict_thetaForm`:
  coercion, compatibility with `thetaFormOfLevel` and `ZLattice.thetaForm`, Fourier coefficients,
  nonvanishing, and noncuspidality for `thetaFormGamma0`.

* B. Schoeneberg, *Elliptic Modular Functions*, Chapter IX.
* W. Ebeling, *Lattices and Codes*, third edition, Chapter 3.
-/

public section

open Module Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {k : ℕ}

/-- **The Hecke–Schoeneberg transformation law.** The theta series of an even full lattice of
rank `2k` transforms under every matrix of `Γ₀(level L)` by its quadratic nebentypus evaluated
at the lower-right entry. -/
theorem IsEven.thetaSeries_slash_of_mem_Gamma0 (hL : IsEven L)
    (hk : finrank ℝ E = 2 * k) {A : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma0 (level L)) :
    thetaSeries L ∣[(k : ℤ)] A =
      hL.nebentypus ℂ ⟨k, by omega⟩ (A 1 1 : ℤ) • thetaSeries L := by
  borelize E
  have hE : Even (finrank ℝ E) := ⟨k, by omega⟩
  apply TauCeti.ModularForm.slash_eq_smul_of_mem_Gamma0_of_pos_odd
    (by simpa using hL.nebentypus_neg_one hE hk)
    (hL.thetaSeries_slash_T _) ?_ hA
  intro B hB hc ha hao
  obtain ⟨a, haeq⟩ := Int.eq_ofNat_of_zero_le ha.le
  obtain ⟨c, hceq⟩ := Int.eq_ofNat_of_zero_le hc.le
  have haodd : Odd a := by rw [haeq] at hao; exact_mod_cast hao
  have hN : level L ∣ c := by
    have h := CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hB
    rw [hceq] at h
    exact_mod_cast h
  have hunit := CongruenceSubgroup.isUnit_intCast_apply_zero_zero_of_mem_Gamma0 hB
  have haN : IsCoprime (a : ℤ) (level L) := by
    rw [← haeq]
    exact isCoprime_comm.mp ((ZMod.coe_int_isUnit_iff_isCoprime _ _).mp hunit)
  have hchar : hL.nebentypus ℂ hE (a : ℤ) = hL.nebentypus ℂ hE (B 1 1 : ℤ) := by
    rw [← haeq]
    exact ((hL.nebentypus_isQuadratic hE).apply_one_one_eq_apply_zero_zero_of_mem_Gamma0 hB).symm
  rw [hL.thetaSeries_slash_eq_jacobiSym_smul hk B haeq hceq haodd hN,
    ← signedDiscr_of_finrank_eq L hk, ← hchar, hL.nebentypus_intCast hE haN,
    TauCeti.kroneckerSym_eq_jacobiSym _ haodd]

/-- The theta series of an even full lattice of rank `2k`, as a modular form on
`Γ₁(level L)` of weight `k`. Its character-space membership is
`ZLattice.thetaFormOfLevel_mem_modFormCharSpace`. -/
noncomputable def thetaFormOfLevel (hL : IsEven L) (hk : finrank ℝ E = 2 * k) :
    ModularForm ((CongruenceSubgroup.Gamma1 (level L)).map (mapGL ℝ)) k where
  toFun := thetaSeries L
  slash_action_eq' A hA := by
    obtain ⟨A, hA, rfl⟩ := hA
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash,
      hL.thetaSeries_slash_of_mem_Gamma0 hk (CongruenceSubgroup.Gamma1_in_Gamma0 _ hA)]
    have hd := (CongruenceSubgroup.mem_Gamma1_iff.mp hA).2
    rw [hd, map_one, one_smul]
  holo' := mdifferentiable_thetaSeries L
  bdd_at_cusps' hc := hL.isBoundedAt_thetaSeries hk (hc.mono (Subgroup.map_le_range _ _))

/-- The underlying function of the general-level theta form is the lattice theta series. -/
@[simp]
theorem coe_thetaFormOfLevel (hL : IsEven L) (hk : finrank ℝ E = 2 * k) :
    ⇑(thetaFormOfLevel hL hk) = thetaSeries L := (rfl)

/-- The general-level theta form lies in the character space of the lattice nebentypus.
Equivalently, it satisfies the classical nebentypus law on `Γ₀(level L)`. -/
theorem thetaFormOfLevel_mem_modFormCharSpace (hL : IsEven L) (hk : finrank ℝ E = 2 * k) :
    thetaFormOfLevel hL hk ∈
      TauCeti.modFormCharSpace k (MulChar.equivToUnitHom (hL.nebentypus ℂ ⟨k, by omega⟩)) := by
  apply (TauCeti.mem_modFormCharSpace_iff_nebentypus _ _ _).mpr
  intro A
  simpa only [coe_thetaFormOfLevel, MulChar.coe_equivToUnitHom,
    MonoidHom.coe_toHomUnits, CongruenceSubgroup.Gamma0Map_apply, ModularForm.SL_slash,
    Matrix.SpecialLinearGroup.coe_GL_eq_mapGL] using
    hL.thetaSeries_slash_of_mem_Gamma0 hk A.property

/-- The general-level theta form is nonzero. -/
@[simp]
theorem thetaFormOfLevel_ne_zero (hL : IsEven L) (hk : finrank ℝ E = 2 * k) :
    thetaFormOfLevel hL hk ≠ 0 :=
  ne_zero_of_coe_eq_thetaSeries L (coe_thetaFormOfLevel hL hk)

/-! ### Uniqueness of the nebentypus and trivial-nebentypus `Γ₀(level L)` forms -/

/-- Because `thetaFormOfLevel` is nonzero, its nebentypus in `TauCeti.modFormCharSpace` is
uniquely determined and equals `MulChar.equivToUnitHom` of `ZLattice.IsEven.nebentypus`. -/
theorem thetaFormOfLevel_mem_modFormCharSpace_iff (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    (χ : (ZMod (level L))ˣ →* ℂˣ) :
    thetaFormOfLevel hL hk ∈ TauCeti.modFormCharSpace k χ ↔
      χ = MulChar.equivToUnitHom (hL.nebentypus ℂ ⟨k, by omega⟩) :=
  ⟨fun h ↦ TauCeti.eq_of_mem_modFormCharSpace_of_ne_zero h
    (thetaFormOfLevel_mem_modFormCharSpace hL hk) (thetaFormOfLevel_ne_zero hL hk),
    fun h ↦ h ▸ thetaFormOfLevel_mem_modFormCharSpace hL hk⟩

/-- For a Dirichlet character `ψ` modulo `level L`, the general-level theta form lies in the
`ψ`-character space if and only if `ψ` is the lattice's nebentypus. -/
theorem thetaFormOfLevel_mem_modFormCharSpace_equivToUnitHom_iff (hL : IsEven L)
    (hk : finrank ℝ E = 2 * k) (ψ : DirichletCharacter ℂ (level L)) :
    thetaFormOfLevel hL hk ∈ TauCeti.modFormCharSpace k (MulChar.equivToUnitHom ψ) ↔
      ψ = hL.nebentypus ℂ ⟨k, by omega⟩ := by
  rw [thetaFormOfLevel_mem_modFormCharSpace_iff, MulChar.equivToUnitHom.apply_eq_iff_eq]

/-- The general-level theta form has trivial nebentypus if and only if the lattice's nebentypus is
`1`. -/
theorem thetaFormOfLevel_mem_modFormCharSpace_one_iff (hL : IsEven L)
    (hk : finrank ℝ E = 2 * k) :
    thetaFormOfLevel hL hk ∈
        TauCeti.modFormCharSpace k (1 : (ZMod (level L))ˣ →* ℂˣ) ↔
      hL.nebentypus ℂ ⟨k, by omega⟩ = 1 := by
  rw [← MulChar.mulEquivToUnitHom.map_one, MulChar.mulEquivToUnitHom_apply,
    thetaFormOfLevel_mem_modFormCharSpace_equivToUnitHom_iff, eq_comm]

/-- **The `Γ₀` theta form of an even lattice with trivial nebentypus.** When the nebentypus
of an even full lattice `L` of rank `2k` is trivial — equivalently, when `signedDiscr L` is a square
(`ZLattice.IsEven.nebentypus_eq_one_iff_isSquare`) — its theta series descends from `Γ₁(level L)`
to a modular form of weight `k` on `Γ₀(level L)` via `TauCeti.modFormCharSpaceOneEquiv`. -/
noncomputable def thetaFormGamma0 (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    (hχ : hL.nebentypus ℂ ⟨k, by omega⟩ = 1) :
    ModularForm ((CongruenceSubgroup.Gamma0 (level L)).map (mapGL ℝ)) k :=
  have : NeZero (level L) := ⟨hL.isIntegral.level_pos.ne'⟩
  TauCeti.modFormCharSpaceOneEquiv (level L) k
    ⟨thetaFormOfLevel hL hk, (thetaFormOfLevel_mem_modFormCharSpace_one_iff hL hk).mpr hχ⟩

/-- The underlying function of the `Γ₀` theta form is the lattice theta series. -/
@[simp]
theorem coe_thetaFormGamma0 (hL : IsEven L) (hk : finrank ℝ E = 2 * k)
    (hχ : hL.nebentypus ℂ ⟨k, by omega⟩ = 1) :
    ⇑(thetaFormGamma0 hL hk hχ) = thetaSeries L := by
  have : NeZero (level L) := ⟨hL.isIntegral.level_pos.ne'⟩
  exact (TauCeti.coe_modFormCharSpaceOneEquiv_apply _).trans (coe_thetaFormOfLevel hL hk)

end ZLattice
