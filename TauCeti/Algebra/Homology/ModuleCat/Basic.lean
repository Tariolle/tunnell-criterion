/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Backport.Patch.Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite


/-!
For a homological complex `K` of modules over a ring, the inclusion of the degree-`n` cycles into
`K.X n` is injective and the class map from the cycles onto the degree-`n` homology is surjective.
These are the elementwise forms of the facts that `K.iCycles n` is a monomorphism and
`K.homologyπ n` is an epimorphism.  Additive maps out of the homology are therefore determined by
their values on classes of cycles (`HomologicalComplex.moduleCat_addMonoidHom_ext_homologyπ`,
`HomologicalComplex.moduleCat_linearMap_ext_homologyπ`).  Dually, the inclusion of the homology
into the opcycles is injective and the projection of `K.X n` onto the opcycles is surjective
(`HomologicalComplex.moduleCat_homologyι_injective`,
`HomologicalComplex.moduleCat_pOpcycles_surjective`).  Chain maps commute with the differentials
and the square of the differential vanishes, on elements (`HomologicalComplex.Hom.comm_apply`,
`HomologicalComplex.d_comp_d_apply`) and as linear maps (`HomologicalComplex.hom_d_comp_hom_d`),
cycles have zero boundary, on elements (`HomologicalComplex.iCycles_d_apply`), and an element
killed by the differential to degree `c.next i` is killed by every differential out of degree `i`
(`HomologicalComplex.d_apply_eq_zero_of_d_next_apply_eq_zero`).  Conversely, an element of
`K.X n` killed by the differential is a cycle, `HomologicalComplex.moduleCatCyclesMk`.  This
constructor directly returns an element of `K.cycles n` for modules over a ring in any universe,
whereas Mathlib's `HomologicalComplex.cyclesMk` returns an element of
`(forget₂ C Ab).obj (K.cycles n)`. In degree zero of a chain complex, every element is a cycle
through `ChainComplex.cycles₀Iso` (`ChainComplex.moduleCat_iCycles_cycles₀Iso_inv_apply`).
A chain map that is a monomorphism in degree `j` reflects the vanishing of the differential into
degree `j` (`HomologicalComplex.d_apply_eq_zero_of_d_f_apply_eq_zero`).
A linear map into `K.X n` whose values are cycles induces a class map into the homology,
`HomologicalComplex.moduleCatHomologyClass`; it is surjective when every cycle is a value, its
kernel consists of the elements sent to boundaries, and chain maps act on it compatibly.
Consequently, when `K` is the union of subcomplexes `L i`, every homology class of `K` comes from
some `L i` (`HomologicalComplex.exists_homologyMap_eq_of_injective`), and a class of `L i` that
vanishes in `K` already vanishes in a larger subcomplex containing every boundary it needs
(`HomologicalComplex.exists_homologyMap_eq_zero_of_injective`).  Two cycles whose difference
is a boundary have the same homology class
(`HomologicalComplex.moduleCat_homologyπ_eq_of_iCycles_sub_eq_d`); conversely, cycles with the same
class differ by the boundary of an element of degree `c.prev n`
(`HomologicalComplex.moduleCat_homologyπ_eq_iff`), and a cycle has zero homology class exactly
when it is a boundary (`HomologicalComplex.moduleCat_homologyπ_eq_zero_iff`); where no
differential enters, such as in degree zero of a cochain complex, a cycle with zero class is zero
(`HomologicalComplex.moduleCat_eq_zero_of_homologyπ_eq_zero`).
In the explicit homology `ker d ⧸ range d` of the short complex `K.sc' i n k`, the class of a
cycle is the quotient class of its underlying element
(`HomologicalComplex.moduleCatHomologyIso_homologyIsoSc'_homologyπ`).
When the homology is finitely generated, finitely many cycles generate all cycles modulo
boundaries (`HomologicalComplex.exists_fin_moduleCat_cycles_generating`).
Cycles are elements of the kernel of the outgoing differential
(`HomologicalComplex.moduleCatCyclesToKer`), that kernel has a homology class map
(`HomologicalComplex.moduleCatKerHomologyClass`), surjective and compatible with chain maps
(`HomologicalComplex.homologyMap_moduleCatKerHomologyClass`), and the image of the incoming
differential, the kernel and the homology form an exact sequence
(`HomologicalComplex.exact_inclusion_moduleCatKerHomologyClass`). So the homology vanishes where
the outgoing differential is injective (`HomologicalComplex.isZero_homology_of_injective_d`), and
it is linearly equivalent to the target of any surjective linear map on that kernel which vanishes
exactly on the image of the incoming differential
(`HomologicalComplex.homologyLinearEquivOfSurjective`). For instance, when no differential enters
and the outgoing one vanishes exactly on the antidiagonal `{(a, -a)}` of a term `M × M`, the
homology is `M` (`HomologicalComplex.homologyLinearEquivOfAddEqZero`).
Given concrete cocycle and coboundary submodules identified with the terms of a cochain complex,
`HomologicalComplex.moduleCatCohomologyClassOfIso` specializes this class map to the cocycles,
with its surjectivity and its kernel described by the coboundaries.  When the differential is a
linear map `δ` under these identifications, the kernels of `δ` and the coboundaries `0, im δ, …`
satisfy the hypotheses of this construction (`HomologicalComplex.moduleCat_d_inv_eq_zero_iff`,
`HomologicalComplex.moduleCat_mem_iff_exists_d_eq_inv`).  A complex of modules is exact
in a degree exactly when the image of the incoming differential is the kernel of the outgoing one
(`HomologicalComplex.exactAt_iff_range_eq_ker`). At a degree where the complex is exact, the
image of the incoming differential, the term and the image of the outgoing differential form a
short exact sequence (`HomologicalComplex.exact_subtype_rangeRestrict`). Linear equivalences
intertwining two differentials up to a unit identify their images and kernels
(`HomologicalComplex.range_d_eq_map_of_linearEquiv`,
`HomologicalComplex.ker_d_eq_map_of_linearEquiv`), restrict to an equivalence of the images
(`HomologicalComplex.boundaryEquivOfLinearEquiv`), and transfer exactness
(`HomologicalComplex.exactAt_iff_of_linearEquiv`).
Next to a vanishing differential, the homology is read off from a linear equivalence `e` of the
term with a module `M`: it is `M` modulo the image of the boundaries when the outgoing differential
vanishes (`HomologicalComplex.homologyEquivQuotOfOutgoingDEqZero`), the image of the cycles when
the incoming one does (`HomologicalComplex.homologyEquivOfIncomingDEqZero`), and `M` itself when
both do (`HomologicalComplex.homologyEquivOfDEqZero`); each sends the class of a cycle `z` to
`e z` or its class
(`HomologicalComplex.homologyEquivQuotOfOutgoingDEqZero_homologyπ`,
`HomologicalComplex.coe_homologyEquivOfIncomingDEqZero_homologyπ`,
`HomologicalComplex.homologyEquivOfDEqZero_homologyπ`).
A chain map restricts to a map between the images of the differentials
(`HomologicalComplex.Hom.boundaryMap`), functorially in the chain map
(`HomologicalComplex.Hom.boundaryMap_comp`), zero on the image of a zero differential
(`HomologicalComplex.Hom.boundaryMap_eq_zero`), injective where the chain map is, and surjective
where the chain map is surjective in the source degree
(`HomologicalComplex.Hom.boundaryMap_surjective`); for a degreewise short exact sequence of
complexes whose third term is exact, these maps form a sequence exact in the middle
(`HomologicalComplex.Hom.exact_boundaryMap`). More generally, without exactness of the third term,
a chain map restricts from the preimage of the target boundaries
(`HomologicalComplex.Hom.comapBoundaryMap`), and at a degree where `K ⟶ L ⟶ M` is exact,
`HomologicalComplex.Hom.comapBoundaryMap` and `HomologicalComplex.Hom.boundaryMap` form an exact
pair (`HomologicalComplex.Hom.exact_comapBoundaryMap_boundaryMap`).  A family of chain endomorphisms
that is locally nilpotent on the degree-`n` term is locally nilpotent on the degree-`n` homology
(`HomologicalComplex.iSup_wordKer_homologyMap_eq_top`), since the homology is a quotient of the
cycles, a submodule of the term.

For a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of complexes of modules, the maps are degreewise
injective, exact and surjective (`CategoryTheory.ShortComplex.ShortExact.moduleCat_injective_f_f`,
`CategoryTheory.ShortComplex.ShortExact.moduleCat_exact_f_f`,
`CategoryTheory.ShortComplex.ShortExact.moduleCat_surjective_g_f`), and the connecting map
sends the class of a cycle of `X₃` with lift `x₂` to the class of the cycle of `X₁` mapping to
`d x₂` (`CategoryTheory.ShortComplex.ShortExact.moduleCat_δ_homologyπ`). Conversely, if a cycle
`z₁` of `X₁` represents the image of a class `x₃` under the connecting map, then `x₃` is
represented by the image of an element `x₂` of `X₂` whose differential is exactly the image of
`z₁` (`CategoryTheory.ShortComplex.ShortExact.moduleCat_exists_d_eq_of_δ_eq`), and such `x₂` is
unique up to boundaries and images of cycles of `X₁`
(`CategoryTheory.ShortComplex.ShortExact.moduleCat_exists_sub_eq_d_add`). For the chains of a
pair of spaces, this produces chains relative to a subspace with a prescribed boundary in the
subspace, such as fundamental chains of a manifold with boundary.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat R) c) (n : ι)

section BoundaryMap

variable {K L M : HomologicalComplex (ModuleCat R) c}

end BoundaryMap

/-- The inclusion of the degree-`n` cycles of a homological complex of modules into its degree-`n`
term is injective. -/
lemma moduleCat_iCycles_injective : Function.Injective (K.iCycles n) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- The class map from the degree-`n` cycles of a homological complex of modules onto its
degree-`n` homology is surjective. -/
lemma moduleCat_homologyπ_surjective : Function.Surjective (K.homologyπ n) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- The differential out of degree `n` of a complex of modules kills every cycle of degree `n`, on
elements. -/
@[simp]
lemma moduleCat_d_iCycles_apply (m : ι) (z : K.cycles n) : K.d n m (K.iCycles n z) = 0 := by
  rw [← ModuleCat.comp_apply, K.iCycles_d]
  rfl

/-- A chain map of complexes of modules acts on cycles as it does on the underlying elements. -/
@[simp]
lemma moduleCat_iCycles_cyclesMap_apply {L : HomologicalComplex (ModuleCat R) c} (φ : K ⟶ L)
    (z : K.cycles n) : L.iCycles n (cyclesMap φ n z) = φ.f n (K.iCycles n z) := by
  rw [← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply]

variable {n} in
/-- An element `x` of `K.X n` killed by the differential `K.d n m` out of degree `n`, as a cycle
of degree `n`. -/
noncomputable def moduleCatCyclesMk (x : K.X n) (m : ι) (hm : c.next n = m)
    (hx : K.d n m x = 0) : K.cycles n :=
  (K.sc n).moduleCatCyclesIso.inv ⟨x, by subst hm; exact hx⟩

/-- The cycle `K.moduleCatCyclesMk x m hm hx` has underlying element `x`. -/
@[simp]
lemma iCycles_moduleCatCyclesMk (x : K.X n) (m : ι) (hm : c.next n = m)
    (hx : K.d n m x = 0) : K.iCycles n (K.moduleCatCyclesMk x m hm hx) = x :=
  (K.sc n).moduleCatCyclesIso_inv_iCycles_apply _

section HomologyClass

variable {n} {m : ι} (hm : c.next n = m) {Z : Type*} [AddCommGroup Z] [Module R Z]
  (j : Z →ₗ[R] K.X n) (hj : ∀ z, K.d n m (j z) = 0)

end HomologyClass

section KerHomologyClass

variable {n} {m : ι} (hm : c.next n = m)

variable {p : ι} (hp : c.prev n = p) {N : Type*} [AddCommGroup N] [Module R N]
  (ψ : LinearMap.ker (K.d n m).hom →ₗ[R] N) (hψ : Function.Surjective ψ)
  (hker : ∀ z, ψ z = 0 ↔ (z : K.X n) ∈ LinearMap.range (K.d p n).hom)

variable {M : Type*} [AddCommGroup M] [Module R M] (e : K.X n ≃ₗ[R] M × M)
  (he : ∀ x, K.d n m x = 0 ↔ (e x).1 + (e x).2 = 0) (h₀ : K.d p n = 0)

end KerHomologyClass

section CochainPresentation

variable (K : CochainComplex (ModuleCat R) ℕ)
variable (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)]
variable (Z B : ∀ n, Submodule R (V n))
variable (e : ∀ n, K.X n ≅ ModuleCat.of R (V n))
variable (hZ : ∀ (n : ℕ) (z : V n),
  z ∈ Z n ↔ K.d n (n + 1) ((e n).inv z) = 0)
variable (hB : ∀ (n : ℕ) (z : V n),
  z ∈ B n ↔ ∃ y : K.X ((ComplexShape.up ℕ).prev n),
    K.d ((ComplexShape.up ℕ).prev n) n y = (e n).inv z)

section Differential

variable {V e} (δ : ∀ n, V n →ₗ[R] V (n + 1))
  (hδ : ∀ n, K.d n (n + 1) ≫ (e (n + 1)).hom = (e n).hom ≫ ModuleCat.ofHom (δ n))
include hδ

end Differential

include hB

end CochainPresentation

variable {K} in
/-- **Homology classes of a union of subcomplexes.** Let `φ i : L i ⟶ K` be chain maps of
complexes of modules that are injective in degree `c.next n`, and suppose every element of `K.X n`
comes from some `L i`. Then every degree-`n` homology class of `K` comes from some `L i`. -/
theorem exists_homologyMap_eq_of_injective {κ : Type*}
    {L : κ → HomologicalComplex (ModuleCat R) c} (φ : ∀ i, L i ⟶ K)
    (hφ : ∀ i, Function.Injective ((φ i).f (c.next n)))
    (h : ∀ x : K.X n, ∃ i y, (φ i).f n y = x) (z : K.homology n) :
    ∃ i y, homologyMap (φ i) n y = z := by
  obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n z
  obtain ⟨i, y, hy⟩ := h (K.iCycles n z)
  -- the lift `y` of the cycle is again a cycle, since its differential maps to zero injectively
  have hdy : (L i).d n (c.next n) y = 0 := hφ i <| by
    rw [← Hom.comm_apply, hy, map_zero, K.moduleCat_d_iCycles_apply]
  refine ⟨i, (L i).homologyπ n ((L i).moduleCatCyclesMk y _ rfl hdy), ?_⟩
  rw [← ModuleCat.comp_apply, homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply K.moduleCat_iCycles_injective
  rw [moduleCat_iCycles_cyclesMap_apply, iCycles_moduleCatCyclesMk, hy]

end HomologicalComplex

namespace HomologicalComplex

/-! ### Linear equivalences intertwining the differentials up to a unit -/

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {C D : HomologicalComplex (ModuleCat R) c}

/-! ### Homology in a degree next to a vanishing differential -/

section HomologyOfDEqZero

variable (K : HomologicalComplex (ModuleCat R) c) {i j k : ι} (hi : c.prev j = i)
  (hk : c.next j = k) {M : Type*} [AddCommGroup M] [Module R M] (e : K.X j ≃ₗ[R] M)

end HomologyOfDEqZero

end HomologicalComplex

namespace ChainComplex

end ChainComplex

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {S : ShortComplex (HomologicalComplex (ModuleCat R) c)} (hS : S.ShortExact)

end CategoryTheory.ShortComplex.ShortExact
