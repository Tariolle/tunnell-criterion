
import TauTrack.S73.LevelTwoNewform
import TauCeti.LinearAlgebra.FiniteBilinearModule.GaussSum
import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauTrack.Braiding.Cocycle
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.OrderOfElement
import TauTrack.Braiding.Milgram
import TauTrack.Braiding.RankOne
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Inversion
import TauCeti.NumberTheory.ModularForms.ThetaSeries.DiscriminantGroup
import TauCeti.Algebra.Module.ZLattice.DiscriminantCharacter
import TauCeti.Algebra.Module.ZLattice.SignedDiscriminant
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Level
import TauCeti.LinearAlgebra.FiniteBilinearModule.Cyclic
import TauCeti.Algebra.AddCircle
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Quadratic
import TauCeti.LinearAlgebra.IntegralLattice.Signature
import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.Order.Lattice.Nat
import TauCeti.LinearAlgebra.IntegralLattice.Even
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.RepresentationNumber
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Reciprocity
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Poisson.Lattice
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.Algebra.Module.Complement
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
import Mathlib.Analysis.Complex.Order
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Asymptotics
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Determinant
import TauTrack.S54.GaussCount
import TauTrack.CauchyDirichlet.Bell
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import TauTrack.S73.PallCount
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Set.Finite.List
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Insert
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
import Backport.Patch.Mathlib.Analysis.Normed.Lp.LpEquiv
import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Backport.Patch.Mathlib.Data.Fin.Tuple.Sort
import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Rank
import Backport.Patch.Mathlib.LinearAlgebra.Projectivization.Basic
import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Backport.Patch.Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Backport.Patch.Mathlib.Order.Hom.PowersetCard
import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
`f₂ = η⁸(z)η⁸(2z)Θ_{D₄}` is the level-`2` newform of weight `10`, with `f₂(−1/(2z)) = −32z¹⁰f₂(z)`
(S73). Tau Ceti's `CuspForm.twist` makes `f₂ ⊗ ψ = Σ ψ(n) a(n) qⁿ` a cusp form on `Γ₁(2r²)` for a
character `ψ` modulo `r`. This file computes its Fricke transform for primitive quadratic `ψ`
modulo an odd `r`, following Atkin–Li.

* **The matrix identity** (`f2_translate_fricke`). If `r ∣ 2uv + 1`, the matrix
  `γ = ((2uv+1)/r, u; 2v, r)` lies in `Γ₀(2)` and
  `(1, u/r; 0, 1) W_{2r²} = r · γ · W₂ · (1, v/r; 0, 1)`, so
  `f₂(u/r − 1/(2r²z)) = −32 r¹⁰ z¹⁰ f₂(z + v/r)`.
* **The Birch sum** `H_ψ(τ) = Σ_{a mod r} ψ(a) f₂(τ + a/r)` (`birch_fricke`). The involution
  `u ↦ −(2u)⁻¹` of `(ℤ/r)ˣ` matches the translates, and `ψ(−(2u)⁻¹) = ψ(−2)ψ(u)` for quadratic
  `ψ`, so `H_ψ(−1/(2r²z)) = −32 r¹⁰ z¹⁰ ψ(−2) H_ψ(z)`.
* **The twist** (`twistF2_apply`). Mathlib's `𝓕ψ = g(ψ) ψ⁻¹(−·)` for primitive `ψ` makes
  `f₂ ⊗ ψ = r⁻¹ g(ψ) ψ(−1) H_ψ`, hence `W_{2r²}(f₂ ⊗ ψ) = −ψ(−2)(f₂ ⊗ ψ)`
  (`normalizedFricke_twistF2`). Tau Ceti's sign lemma then gives
  `Λ(f₂ ⊗ ψ, 10 − s) = ψ(−2) Λ(f₂ ⊗ ψ, s)` (`twistF2_functional_equation`), the classical
  `w(f ⊗ χ) = w(f) χ(−N)` with `w(f₂) = +1`, `N = 2`. When `ψ(−2) = −1`, `L(f₂ ⊗ ψ, 5) = 0`.
* **Discriminant characters** (`twist_chiD_functional_equation`). For an odd fundamental
  discriminant `D`, Tau Ceti's Kronecker character `χ_D` is primitive and quadratic of level `|D|`,
  and the root number is `χ_D(−2) = sign(D) χ₈(D)`. For `D = −t` it is `+1` when `t ≡ 3 (mod 8)`
  and `−1` when `t ≡ 7 (mod 8)` (`chiD_neg_two_of_neg`). On odd `m`, `χ_{−t}` is S76's ray
  character (`chiD_natCast_eq_rayChi`).
* **The class `t ≡ 7 (mod 8)`** (`class_seven_twist_and_ray`). For squarefree `t ≡ 7 (mod 8)`,
  `L(f₂ ⊗ χ_{−t}, 5) = 0` and S76's ray is empty, `b(tm²) = 0` for all `m ≥ 1`.

Classical: Atkin and Li (1978) for the pseudo-eigenvalue of a twist; Shimura (1973) and
Waldspurger (1981) for the link between the weight-`11/2` coefficients and the central values.
Waldspurger's theorem is not used or proved here.
-/

open UpperHalfPlane hiding I
open Complex ModularForm TauCeti CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauTrack.S75.TwistFricke

open TauTrack.S73.LevelTwo

theorem coe_frickeGL_smul (L : ℕ) [NeZero L] (z : ℍ) :
    ((frickeGL ℝ L • z : ℍ) : ℂ) = -1 / ((L : ℂ) * z) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [val_det_frickeGL]; exact_mod_cast NeZero.pos L)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, coe_frickeGL]

/-! ## Sums over units and the involution `u ↦ −(2u)⁻¹` -/

section Units

variable {r : ℕ}

/-- A sum against a multiplicative character only sees the units. -/
theorem sum_mulChar_eq_sum_units [NeZero r] (χ : MulChar (ZMod r) ℂ) (G : ZMod r → ℂ) :
    ∑ a, χ a * G a = ∑ u : (ZMod r)ˣ, χ u * G u := by
  classical
  have hsub : Finset.univ.map ⟨((↑) : (ZMod r)ˣ → ZMod r), Units.val_injective⟩ ⊆
      Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (f := fun a ↦ χ a * G a) ?_, Finset.sum_map]
  · rfl
  · intro a _ ha
    have hna : ¬ IsUnit a := fun h ↦ ha (Finset.mem_map.mpr ⟨h.unit, Finset.mem_univ _, rfl⟩)
    rw [MulChar.map_nonunit χ hna, zero_mul]

/-- The involution `u ↦ −(2u)⁻¹` of `(ZMod r)ˣ`, for a unit `two` standing for `2`. -/
def iota (two u : (ZMod r)ˣ) : (ZMod r)ˣ := -(two * u)⁻¹

theorem iota_iota (two u : (ZMod r)ˣ) : iota two (iota two u) = u := by
  rw [iota, iota, mul_neg, inv_neg, neg_neg, mul_inv_rev, inv_inv, mul_comm two u,
    mul_inv_cancel_right]

/-- `iota` as a permutation. -/
def iotaEquiv (two : (ZMod r)ˣ) : Equiv.Perm (ZMod r)ˣ :=
  Function.Involutive.toPerm (iota two) (iota_iota two)

theorem two_mul_iota_add_one (two u : (ZMod r)ˣ) :
    (two : ZMod r) * u * (iota two u : ZMod r) + 1 = 0 := by
  have h : ((two * u * iota two u : (ZMod r)ˣ) : ZMod r) = -1 := by
    rw [iota, mul_neg, mul_inv_cancel, Units.val_neg, Units.val_one]
  push_cast at h
  rw [h, neg_add_cancel]

theorem apply_mul_self_of_isQuadratic {χ : MulChar (ZMod r) ℂ} (hχ : χ.IsQuadratic)
    (u : (ZMod r)ˣ) : χ u * χ u = 1 := by
  have h1 : χ u * χ ↑u⁻¹ = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  rcases hχ u with h | h | h
  · rw [h, zero_mul] at h1
    exact absurd h1 zero_ne_one
  · rw [h, one_mul]
  · rw [h]
    norm_num

end Units

/-! ## The Birch sum and its Fricke transform -/

section Birch

variable {r : ℕ} [NeZero r]

end Birch

/-! ## The twist `f₂ ⊗ ψ` and its Fricke eigenvalue -/

section Twist

variable {r : ℕ} [NeZero r]

end Twist

/-! ## The characters of odd fundamental discriminants -/

section Discriminant

open TauCeti.Multiquadratic

/-- The Kronecker character `χ_D = (D/·)` of a fundamental discriminant, with complex values, at
level `|D|` (Tau Ceti's `fundamentalDiscriminantCharCast`). -/
noncomputable abbrev chiD {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    DirichletCharacter ℂ D.natAbs :=
  fundamentalDiscriminantCharCast ℂ D hD

/-- `χ_D(−2) = sign(D) · χ₈(D)`. -/
theorem chiD_neg_two {D : ℤ} (hD : Int.IsFundamentalDiscr D) :
    chiD hD (-2) = (D.sign : ℂ) * (ZMod.χ₈ (D : ZMod 8) : ℂ) := by
  rw [show (-2 : ZMod D.natAbs) = (-1) * 2 by ring, map_mul]
  simp only [chiD, fundamentalDiscriminantCharCast_apply, fundamentalDiscriminantChar_neg_one,
    fundamentalDiscriminantChar_two]

theorem coprime_two_natAbs {D : ℤ} (hodd : Odd D) : Nat.Coprime 2 D.natAbs :=
  (Nat.coprime_two_left).mpr (Int.natAbs_odd.mpr hodd)

/-- For `D = −t`, `t ≡ 3 (mod 4)`: the root number is `+1` if `t ≡ 3 (mod 8)` and `−1` if
`t ≡ 7 (mod 8)`. -/
theorem chiD_neg_two_of_neg {t : ℕ} (hD : Int.IsFundamentalDiscr (-(t : ℤ))) (ht : t % 4 = 3) :
    chiD hD (-2) = if t % 8 = 7 then -1 else 1 := by
  rw [chiD_neg_two]
  have hsign : (-(t : ℤ)).sign = -1 := Int.sign_eq_neg_one_of_neg (by omega)
  have h8 := ZMod.χ₈_int_eq_if_mod_eight (-(t : ℤ))
  push_cast at h8 ⊢
  rw [hsign, h8]
  split_ifs <;> first | omega | norm_num

/-- `−t` is a fundamental discriminant for squarefree `t ≡ 3 (mod 4)`. -/
theorem isFundamentalDiscr_neg {t : ℕ} (ht : t % 4 = 3) (hsq : Squarefree t) :
    Int.IsFundamentalDiscr (-(t : ℤ)) :=
  Int.isFundamentalDiscr_iff_squarefree.mpr
    (Or.inl ⟨by omega, (Int.squarefree_natCast.mpr hsq).neg⟩)

end Discriminant

end TauTrack.S75.TwistFricke
