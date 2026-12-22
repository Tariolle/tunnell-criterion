
import Mathlib.NumberTheory.ModularForms.LFunction
import TauCeti.NumberTheory.ModularForms.LFunction.Basic
import TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation
import TauCeti.NumberTheory.ModularForms.ThetaSeries.RealModel
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Nebentypus
import TauCeti.Algebra.Module.ZLattice.SignedDiscriminant
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Level
import TauCeti.LinearAlgebra.FiniteBilinearModule.Cyclic
import TauCeti.Algebra.AddCircle
import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Quadratic
import TauCeti.LinearAlgebra.IntegralLattice.Signature
import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.Order.Lattice.Nat
import TauCeti.LinearAlgebra.IntegralLattice.Even
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.RepresentationNumber
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Normalized
import TauCeti.NumberTheory.ModularForms.Degeneracy
import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
import TauTrack.S52.EtaPairForm
import TauCeti.NumberTheory.MulChar.Orthogonality
import TauCeti.NumberTheory.MulChar.Cyclic
import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauTrack.S54.Level27Series
import TauTrack.S54.Eta16Series
import TauTrack.S54.Modularity32
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.LegendreSymbol.Basic
import TauTrack.S54.Eta32Form
import TauTrack.S56.EulerSigma
import TauTrack.S56.Ladder32Eta
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic
import TauTrack.S69.LocalRankin
import TauTrack.Zeta12.JacobiHecke
import TauTrack.S56.RungEuler
import TauTrack.S56.Ladder27
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.NormNum.LegendreSymbol
import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
import Backport.Patch.Mathlib.Algebra.QuadraticAlgebra.Basic
import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Backport.Patch.Mathlib.Data.Nat.Squarefree
import Backport.Patch.Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Backport.Patch.Mathlib.NumberTheory.ModularForms.LFunction
import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
import Backport.Patch.Mathlib.RingTheory.Int.Basic
import Backport.Patch.Mathlib.RingTheory.Trace.Basic
import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic


/-!
S69 stage 4(d) (`docs/S69-RANKIN-SELBERG-P.md`). For `f` of weight `k` and character `χ`, and
`g` of weight `k + 1` and character `ψ`, on `Γ₀(N)`, the function

  `H(z) = f(z) · \overline{g(z)} · y^{k+1}`   (`pairing`)

satisfies, for `γ ∈ Γ₀(N)` with bottom row `(c, d)`,

  `H(γz) = χ(d) \overline{ψ(d)} (cz + d)^{−1} H(z)`   (`pairing_smul`).

So `H` has weight `−1` and character `χψ̄` (for `S69`: `f₁` of weight 2 with `χ₁₂`, `f₂` of weight 3
with `χ₋₃`, so `χψ̄ = χ₁₂χ₋₃ = χ₋₄`). This is the graded-monoid fact of `docs/ETA-MONOID.md` on the
level of functions: weights add (`k − (k + 1) = −1`, with `ḡ` of weight `−(k+1)` in the holomorphic
variable and `y^{k+1}` cancelling the antiholomorphic part) and characters multiply. It is what
makes `H(z) y^{−1} E_φ(z, s)` invariant under `Γ₀(N)`.

`charSpace_smul` is the pointwise form `f(γz) = χ(d)(cz + d)^k f(z)` of membership in
TauCeti's `functionCharSpace`.
-/

open TauCeti TauCeti.ModularForm UpperHalfPlane ModularGroup CongruenceSubgroup
open scoped UpperHalfPlane MatrixGroups ComplexConjugate

namespace TauTrack.S69.PairingWeight

variable {N : ℕ} [NeZero N]

/-- The character value at the lower-right entry of `γ ∈ Γ₀(N)`. -/
noncomputable abbrev chiAt (χ : (ZMod N)ˣ →* ℂˣ) (γ : Gamma0 N) : ℂ :=
  (χ ((Gamma0Map N).toHomUnits γ) : ℂ)

omit [NeZero N] in
/-- **Pointwise form of the character space**: `f(γz) = χ(d)(cz + d)^k f(z)`. -/
theorem charSpace_smul {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ} {f : ℍ → ℂ}
    (hf : f ∈ functionCharSpace k χ) (γ : Gamma0 N) (z : ℍ) :
    f ((γ : SL(2, ℤ)) • z) = chiAt χ γ * denom (γ : SL(2, ℤ)) z ^ k * f z := by
  have h := congrFun (hf γ) z
  rw [show Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)) = ((γ : SL(2, ℤ)) : GL (Fin 2) ℝ)
    from rfl, ← ModularForm.SL_slash, ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul] at h
  have hD : denom (γ : SL(2, ℤ)) z ≠ 0 := denom_ne_zero _ z
  rw [zpow_neg, ← div_eq_mul_inv, div_eq_iff (zpow_ne_zero _ hD)] at h
  rw [h, chiAt]
  ring

/-- **The Shimura integrand** `f · ḡ · y^{k+1}`. -/
noncomputable def pairing (k : ℕ) (f g : ℍ → ℂ) (z : ℍ) : ℂ :=
  f z * conj (g z) * ((z.im ^ (k + 1) : ℝ) : ℂ)

theorem normSq_denom_eq (γ : SL(2, ℤ)) (z : ℍ) :
    ((Complex.normSq (denom γ z) : ℝ) : ℂ) = denom γ z * conj (denom γ z) := by
  rw [Complex.mul_conj]

/-- **Weight `−1`, character `χψ̄`**: `H(γz) = χ(d) ψ̄(d) (cz + d)^{−1} H(z)`. -/
theorem pairing_smul {k : ℕ} {χ ψ : (ZMod N)ˣ →* ℂˣ} {f g : ℍ → ℂ}
    (hf : f ∈ functionCharSpace k χ) (hg : g ∈ functionCharSpace (k + 1 : ℕ) ψ)
    (γ : Gamma0 N) (z : ℍ) :
    pairing k f g ((γ : SL(2, ℤ)) • z) =
      chiAt χ γ * conj (chiAt ψ γ) * (denom (γ : SL(2, ℤ)) z)⁻¹ * pairing k f g z := by
  have hD : denom (γ : SL(2, ℤ)) z ≠ 0 := denom_ne_zero _ z
  have hDc : conj (denom (γ : SL(2, ℤ)) z) ≠ 0 := (map_ne_zero _).mpr hD
  rw [pairing, pairing, charSpace_smul hf, charSpace_smul hg, ModularGroup.im_smul_eq_div_normSq,
    div_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow, normSq_denom_eq]
  simp only [zpow_natCast, map_mul, map_pow]
  field_simp
  ring

end TauTrack.S69.PairingWeight
