
import TauTrack.Siegel.LatticeCholesky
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
import TauCeti.NumberTheory.ModularForms.ThetaSeries.RealModel
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Nebentypus
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Inversion
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cusp
import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Rank


/-!
Single shared implementation backing `GramPrime` (`GrossZagier/GramPrime`), `Gram32`
(`GrossZagier/TunnellQuaternions`), `Gram37` (`S52/Theta37`, `S52/Shells37`, `S52/Cusp37`), and
`Gram389` (`BSDLadder/Newform389Lattices`):

* `EvenQuatGram N`: a symmetric even `4 × 4` integer Gram matrix `G` with scaled inverse
  `G * A = diag(N)` (`A` integral with even diagonal), `det G = N²`, and positive definiteness on
  `ℚ⁴`.
* Shared `IntegralLattice` model (`lattice`, `isEven_lattice`, `isPosDef_lattice`,
  `determinant_lattice`, `level_lattice_dvd`, `level_lattice` for prime `N`), weight-2 theta series
  on `Γ₀(N)` (`thetaForm`, `coe_thetaForm`, `qExpansion_thetaForm_coeff`, `halfDiff`,
  `dualTheta`, `thetaForm_S_smul`), and Cauchy–Schwarz box shell counting (`coord_sq_le`,
  `coordEquiv`, `representationNumber_eq_shellCount`).
* Automatic bridge `EvenQuatGram.posDefEvenQuaternary : PosDefEvenQuaternary c.G` into
  `TauTrack.Siegel.LatticeCholesky` via rational `LDLᵀ` factorization.
-/

open Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open Filter Topology
open scoped MatrixGroups

namespace TauTrack.Siegel

open TauCeti.IntegralLattice TauTrack.Siegel.LatticeCholesky

/-- A sum of four squares in triangular form is positive away from 0. -/
theorem pos_of_squares (x : Fin 4 → ℚ) (hx : x ≠ 0) {d0 d1 d2 d3 : ℚ} (h0 : 0 < d0) (h1 : 0 < d1)
    (h2 : 0 < d2) (h3 : 0 < d3) (l01 l02 l03 l12 l13 l23 : ℚ) :
    0 < d0 * (x 0 + l01 * x 1 + l02 * x 2 + l03 * x 3) ^ 2 +
      d1 * (x 1 + l12 * x 2 + l13 * x 3) ^ 2 + d2 * (x 2 + l23 * x 3) ^ 2 + d3 * x 3 ^ 2 := by
  have e0 := mul_nonneg h0.le (sq_nonneg (x 0 + l01 * x 1 + l02 * x 2 + l03 * x 3))
  have e1 := mul_nonneg h1.le (sq_nonneg (x 1 + l12 * x 2 + l13 * x 3))
  have e2 := mul_nonneg h2.le (sq_nonneg (x 2 + l23 * x 3))
  have e3 := mul_nonneg h3.le (sq_nonneg (x 3))
  by_contra hle
  have z3 : d3 * x 3 ^ 2 = 0 := by linarith
  have z2 : d2 * (x 2 + l23 * x 3) ^ 2 = 0 := by linarith
  have z1 : d1 * (x 1 + l12 * x 2 + l13 * x 3) ^ 2 = 0 := by linarith
  have z0 : d0 * (x 0 + l01 * x 1 + l02 * x 2 + l03 * x 3) ^ 2 = 0 := by linarith
  have x3 : x 3 = 0 := by simpa [h3.ne'] using z3
  have x2 : x 2 = 0 := by
    rw [x3] at z2
    simpa [h2.ne'] using z2
  have x1 : x 1 = 0 := by
    rw [x2, x3] at z1
    simpa [h1.ne'] using z1
  have x0 : x 0 = 0 := by
    rw [x1, x2, x3] at z0
    simpa [h0.ne'] using z0
  apply hx
  ext i
  fin_cases i <;> simp [x0, x1, x2, x3]

/-- The sum of `p` over the integers `−b, …, b`. -/
def sumZ (b : ℕ) (p : ℤ → ℕ) : ℕ := ∑ k ∈ Finset.range (2 * b + 1), p ((k : ℤ) - b)

/-- The number of integer points of the box `|xᵢ| ≤ bᵢ` with `xᵀGx = n`. -/
def shellCount (G : Matrix (Fin 4) (Fin 4) ℤ) (b0 b1 b2 b3 : ℕ) (n : ℤ) : ℕ :=
  sumZ b0 fun a ↦ sumZ b1 fun b ↦ sumZ b2 fun c ↦ sumZ b3 fun d ↦
    if qf G a b c d = n then 1 else 0

theorem sumZ_eq (b : ℕ) (p : ℤ → ℕ) : sumZ b p = ∑ a ∈ Finset.Icc (-(b : ℤ)) b, p a := by
  rw [sumZ]
  refine Finset.sum_bij (fun k _ ↦ (k : ℤ) - b) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k _ k' _ h
    omega
  · intro a ha
    rw [Finset.mem_Icc] at ha
    exact ⟨(a + b).toNat, by rw [Finset.mem_range]; omega, by omega⟩
  · intros
    rfl

/-- An even positive-definite quaternary quadratic form of determinant `N²` and level dividing `N`,
witnessed by its Gram matrix `G` and integral scaled inverse `A = N · G⁻¹` with even diagonal. -/
structure EvenQuatGram (N : ℕ) where
  /-- The Gram matrix. -/
  G : Matrix (Fin 4) (Fin 4) ℤ
  /-- `N · G⁻¹`. -/
  A : Matrix (Fin 4) (Fin 4) ℤ
  symm : G.IsSymm
  even : ∀ i, Even (G i i)
  evenA : ∀ i, Even (A i i)
  mul : G * A = Matrix.diagonal fun _ ↦ (N : ℤ)
  det : G.det = (N : ℤ) ^ 2
  pos : ∀ x : Fin 4 → ℚ, x ≠ 0 → 0 < ∑ i, x i * ∑ j, ((G i j : ℤ) : ℚ) * x j

namespace EvenQuatGram

variable {N : ℕ} (c : EvenQuatGram N)

/-- The lattice `ℤ⁴ ⊂ ℚ⁴` with Gram matrix `c.G`. -/
noncomputable def lattice : IntegralLattice (Fin 4 → ℚ) :=
  ofGramMatrix (Pi.basisFun ℚ (Fin 4)) c.G c.symm

theorem isEven_lattice : c.lattice.IsEven :=
  (isEven_ofGramMatrix_iff _ _ _).mpr c.even

theorem isPosDef_lattice : c.lattice.IsPosDef := by
  rw [isPosDef_iff]
  intro x hx
  rw [lattice, form_ofGramMatrix_basisFun_apply]
  exact c.pos x hx

theorem determinant_lattice : c.lattice.determinant = (N : ℤ) ^ 2 := by
  rw [lattice, determinant_ofGramMatrix, c.det]

instance instIsNondegenerate [NeZero N] : c.lattice.IsNondegenerate :=
  ⟨(c.lattice.determinant_ne_zero_iff).mp (by
    rw [determinant_lattice]
    exact pow_ne_zero 2 (by exact_mod_cast NeZero.ne N))⟩

/-- The level divides `N`: `N · G⁻¹` is integral with even diagonal. -/
theorem level_lattice_dvd [NeZero N] : c.lattice.level ∣ N := by
  have h := (c.lattice.level_dvd_iff_gramMatrix
    (ofGramMatrix.basis (Pi.basisFun ℚ (Fin 4)) c.G c.symm) N).mpr ?_
  · exact_mod_cast h
  refine ⟨c.A, c.evenA, ?_⟩
  have hG : c.lattice.gramMatrix (ofGramMatrix.basis (Pi.basisFun ℚ (Fin 4)) c.G c.symm) = c.G :=
    gramMatrix_ofGramMatrix _ _ _
  rw [hG]
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hmul : c.G.map (Int.cast : ℤ → ℚ) * ((1 / (N : ℚ)) • c.A.map (Int.cast : ℤ → ℚ)) = 1 := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M.map (Int.cast : ℤ → ℚ)) c.mul
    simp only [Matrix.map_mul_intCast] at h
    rw [Matrix.mul_smul, h]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs <;> simp [hN0]
  rw [Matrix.inv_eq_right_inv hmul, smul_smul]
  simp [hN0]

theorem finrank_lattice : finrank ℤ c.lattice = 4 := by
  rw [finrank_carrier, Module.finrank_fin_fun]

/-- The signed discriminant of the real model is `N²`. -/
theorem signedDiscr_realModel_lattice :
    ZLattice.signedDiscr (c.lattice.realModel c.isPosDef_lattice) = (N : ℤ) ^ 2 := by
  rw [signedDiscr_realModel, finrank_lattice, determinant_lattice]
  norm_num

/-- The nebentypus is trivial: the discriminant `N²` is a square. -/
theorem nebentypus_realModel_lattice :
    ((isEven_realModel_iff _ c.isPosDef_lattice).mpr c.isEven_lattice).nebentypus ℂ
      ⟨2, by simp [finrank_carrier]⟩ = 1 :=
  (ZLattice.IsEven.nebentypus_eq_one_iff_isSquare _ _).mpr
    ⟨N, by rw [signedDiscr_realModel_lattice]; ring⟩

/-- **The theta series of the lattice as a modular form of weight 2 on `Γ₀(N)`.** -/
noncomputable def thetaForm [NeZero N] : ModularForm ((Gamma0 N).map (mapGL ℝ)) 2 :=
  ModularForm.restrict
    (Subgroup.map_mono (CongruenceSubgroup.Gamma0_le_Gamma0_of_dvd
      (by rw [level_realModel]; exact c.level_lattice_dvd)))
    (ZLattice.thetaFormGamma0
      ((isEven_realModel_iff _ c.isPosDef_lattice).mpr c.isEven_lattice)
      (k := 2) (by simp [finrank_carrier])
      c.nebentypus_realModel_lattice)

theorem coe_thetaForm [NeZero N] :
    ⇑c.thetaForm = ZLattice.thetaSeries (c.lattice.realModel c.isPosDef_lattice) := by
  funext z
  unfold thetaForm
  rw [ModularForm.coe_restrict, ZLattice.coe_thetaFormGamma0]

/-- **The coefficients are representation numbers**: the `m`-th coefficient is the number of
vectors with `Q = 2m`. -/
theorem qExpansion_thetaForm_coeff [NeZero N] (m : ℕ) :
    (qExpansion 1 c.thetaForm).coeff m = (c.lattice.representationNumber (2 * m) : ℂ) := by
  rw [coe_thetaForm]
  exact c.isEven_lattice.qExpansion_thetaSeries_realModel_coeff c.isPosDef_lattice m

/-! ### Coordinates and Cauchy–Schwarz Shell Bounds -/

/-- `G · A = N`, entry by entry, over `ℚ`. -/
theorem row_mul (k i : Fin 4) :
    ∑ j, ((c.G k j : ℤ) : ℚ) * ((c.A j i : ℤ) : ℚ) = if k = i then (N : ℚ) else 0 := by
  have h := congrFun (congrFun c.mul k) i
  rw [Matrix.mul_apply, Matrix.diagonal_apply] at h
  have h' := congrArg (Int.cast : ℤ → ℚ) h
  push_cast at h'
  exact h'

/-- The form in coordinates. -/
theorem form_lattice (x y : Fin 4 → ℚ) :
    c.lattice.form x y = ∑ i, x i * ∑ j, ((c.G i j : ℤ) : ℚ) * y j :=
  form_ofGramMatrix_basisFun_apply _ _ _ _

/-- **The box.** `N · xᵢ² ≤ Q(x) · Aᵢᵢ` (Cauchy–Schwarz against a column of `G⁻¹`). -/
theorem coord_sq_le [NeZero N] (x : Fin 4 → ℚ) (i : Fin 4) :
    (N : ℚ) * x i ^ 2 ≤ c.lattice.form x x * ((c.A i i : ℤ) : ℚ) := by
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hpos : (0 : ℚ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set y : Fin 4 → ℚ := fun j ↦ ((c.A j i : ℤ) : ℚ) / N with hy
  have hGy : ∀ k, ∑ j, ((c.G k j : ℤ) : ℚ) * y j = if k = i then 1 else 0 := by
    intro k
    have h := c.row_mul k i
    simp only [hy, mul_div_assoc']
    rw [← Finset.sum_div, h]
    split_ifs <;> simp [hN0]
  have hxy : c.lattice.form x y = x i := by
    rw [form_lattice]
    simp only [hGy, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hyy : c.lattice.form y y = ((c.A i i : ℤ) : ℚ) / N := by
    rw [form_lattice]
    simp only [hGy, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hy]
  have hyx : c.lattice.form y x = x i := by
    rw [← hxy]
    exact c.lattice.isSymm.eq y x
  have hs : ∀ z, 0 ≤ c.lattice.form z z := by
    intro z
    have hp' := c.isPosDef_lattice
    rw [isPosDef_iff] at hp'
    by_cases hz : z = 0
    · simp [hz]
    · exact (hp' z hz).le
  have hcs := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le c.lattice.form hs x y
  rw [hxy, hyx, hyy] at hcs
  have e : c.lattice.form x x * (((c.A i i : ℤ) : ℚ) / N) * N =
      c.lattice.form x x * ((c.A i i : ℤ) : ℚ) := by
    field_simp
  nlinarith

/-- Integer coordinates on the lattice. -/
noncomputable def coordEquiv : (Fin 4 → ℤ) ≃ₗ[ℤ] c.lattice :=
  ofGramMatrixBasisFunEquiv c.G c.symm

theorem coe_coordEquiv (v : Fin 4 → ℤ) :
    (c.coordEquiv v : Fin 4 → ℚ) = fun j ↦ (v j : ℚ) :=
  coe_ofGramMatrixBasisFunEquiv_apply _ _ _

/-- The lattice point with integer coordinates `(a, b, c, d)`. -/
noncomputable def point (t : ℤ × ℤ × ℤ × ℤ) : c.lattice :=
  c.coordEquiv ![t.1, t.2.1, t.2.2.1, t.2.2.2]

theorem point_injective : Function.Injective c.point := by
  intro s t h
  have h' := c.coordEquiv.injective h
  have h0 := congrFun h' 0
  have h1 := congrFun h' 1
  have h2 := congrFun h' 2
  have h3 := congrFun h' 3
  simp at h0 h1 h2 h3
  exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))

/-- The norm of a lattice point is `qf` of its coordinates. -/
theorem norm_point (t : ℤ × ℤ × ℤ × ℤ) :
    c.lattice.norm (c.point t : Fin 4 → ℚ) = (qf c.G t.1 t.2.1 t.2.2.1 t.2.2.2 : ℤ) := by
  rw [norm_apply, point, coe_coordEquiv, form_lattice]
  simp [Fin.sum_univ_four, qf]
  ring

/-- **The representation number is a count over a box**, when the box is large enough. -/
theorem representationNumber_eq_shellCount [NeZero N] (n b0 b1 b2 b3 : ℕ)
    (h0 : (n : ℤ) * c.A 0 0 < N * ((b0 : ℤ) + 1) ^ 2)
    (h1 : (n : ℤ) * c.A 1 1 < N * ((b1 : ℤ) + 1) ^ 2)
    (h2 : (n : ℤ) * c.A 2 2 < N * ((b2 : ℤ) + 1) ^ 2)
    (h3 : (n : ℤ) * c.A 3 3 < N * ((b3 : ℤ) + 1) ^ 2) :
    c.lattice.representationNumber (n : ℚ) = shellCount c.G b0 b1 b2 b3 n := by
  classical
  set F : Finset (ℤ × ℤ × ℤ × ℤ) :=
    (Finset.Icc (-(b0 : ℤ)) b0 ×ˢ Finset.Icc (-(b1 : ℤ)) b1 ×ˢ Finset.Icc (-(b2 : ℤ)) b2 ×ˢ
      Finset.Icc (-(b3 : ℤ)) b3).filter fun t ↦ qf c.G t.1 t.2.1 t.2.2.1 t.2.2.2 = n with hF
  have hset : c.lattice.vectorsOfNorm (n : ℚ) = c.point '' (F : Set (ℤ × ℤ × ℤ × ℤ)) := by
    ext x
    simp only [mem_vectorsOfNorm, Set.mem_image, Finset.mem_coe]
    constructor
    · intro hx
      set v := c.coordEquiv.symm x with hv
      have hpt : c.point (v 0, v 1, v 2, v 3) = x := by
        rw [point]
        have e : ![v 0, v 1, v 2, v 3] = v := by
          ext i
          fin_cases i <;> rfl
        rw [e, hv, LinearEquiv.apply_symm_apply]
      have hq : qf c.G (v 0) (v 1) (v 2) (v 3) = n := by
        have h := c.norm_point (v 0, v 1, v 2, v 3)
        rw [hpt, hx] at h
        exact_mod_cast h.symm
      have hcoord : ∀ i, ((x : Fin 4 → ℚ) i) = (v i : ℚ) := by
        intro i
        rw [← hpt, point, coe_coordEquiv]
        fin_cases i <;> rfl
      have hbound : ∀ i (b : ℕ), (n : ℤ) * c.A i i < N * ((b : ℤ) + 1) ^ 2 →
          -(b : ℤ) ≤ v i ∧ v i ≤ b := by
        intro i b hb
        have h := c.coord_sq_le (x : Fin 4 → ℚ) i
        rw [← norm_apply, hx, hcoord i] at h
        have h' : (N : ℤ) * v i ^ 2 ≤ (n : ℤ) * c.A i i := by exact_mod_cast h
        have hN1 : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
        have hlt : v i ^ 2 < ((b : ℤ) + 1) ^ 2 := by
          by_contra hge
          have hge' := not_lt.mp hge
          nlinarith
        have habs := abs_lt_of_sq_lt_sq hlt (by positivity)
        rw [abs_lt] at habs
        constructor <;> omega
      refine ⟨(v 0, v 1, v 2, v 3), ?_, hpt⟩
      rw [hF, Finset.mem_filter]
      refine ⟨?_, hq⟩
      simp only [Finset.mem_product, Finset.mem_Icc]
      exact ⟨hbound 0 b0 h0, hbound 1 b1 h1, hbound 2 b2 h2, hbound 3 b3 h3⟩
    · rintro ⟨t, ht, rfl⟩
      rw [hF, Finset.mem_filter] at ht
      rw [c.norm_point t, ht.2]
      norm_cast
  rw [representationNumber_def, hset, Set.ncard_image_of_injective _ c.point_injective,
    Set.ncard_coe_finset, hF, Finset.card_filter, Finset.sum_product, shellCount, sumZ_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_product, sumZ_eq]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_product, sumZ_eq]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [sumZ_eq]

/-! ### Inversion and Cusp Limits -/

/-! ### Automatic Bridge to `Siegel.LatticeCholesky` -/

end EvenQuatGram

end TauTrack.Siegel
