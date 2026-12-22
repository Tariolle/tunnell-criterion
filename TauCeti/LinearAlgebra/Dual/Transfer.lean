/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.FiniteDimensional.Basic


/-!
Let `A` be a commutative algebra over `R` and let `t : A →ₗ[R] R` have perfect
multiplication pairing. Composing with `t` identifies the `A`-valued dual of every
`A`-module with its `R`-valued dual. No freeness of the module over `A` is needed.
For a Gorenstein order with a chosen generator of its base-ring dual, this is the
comparison between order-valued and base-ring-valued lattice duals.

The inverse sends `f` to the unique functional `g` satisfying
`t (a * g m) = f (a • m)`. This is the explicit restriction–coinduction adjunction
composed with the perfect multiplication pairing. The comparison is natural in the
module and transports extension of functionals and reflexivity.

* D. Burns, R. Sakamoto and T. Sano, *On the theory of higher rank Euler, Kolyvagin
  and Stark systems, II*, §4.3, for Gorenstein orders and their lattice coefficients.
-/

public section

noncomputable section

namespace LinearMap

section Semiring

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- Transfer an algebra-valued functional to a base-ring-valued functional. -/
def dualTransfer (t : A →ₗ[R] R) : (M →ₗ[A] A) →ₗ[R] (M →ₗ[R] R) :=
  compRight R t ∘ₗ restrictScalarsₗ R A M A R

/-- The transferred functional is composition with the trace. -/
@[simp]
theorem dualTransfer_apply (t : A →ₗ[R] R) (f : M →ₗ[A] A) (m : M) :
    t.dualTransfer f m = t (f m) := (rfl)

/-- An injective multiplication pairing separates elements by their products under the trace. -/
theorem eq_of_forall_apply_mul_eq (t : A →ₗ[R] R)
    (ht : Function.Injective ((mul R A).compr₂ t)) {x y : A}
    (h : ∀ a, t (x * a) = t (y * a)) : x = y :=
  ht (LinearMap.ext fun a ↦ by simpa using h a)

/-- An injective multiplication pairing makes transfer injective on module duals. -/
theorem dualTransfer_injective (t : A →ₗ[R] R)
    (ht : Function.Injective ((mul R A).compr₂ t)) :
    Function.Injective (t.dualTransfer (M := M)) := by
  intro f g h
  ext m
  apply t.eq_of_forall_apply_mul_eq ht
  intro a
  simpa [mul_comm] using congrArg (fun l : M →ₗ[R] R ↦ l (a • m)) h

variable (t : A →ₗ[R] R) [((mul R A).compr₂ t).IsPerfPair]

/-- Every base-ring-valued functional lifts through a perfect trace. -/
theorem dualTransfer_surjective : Function.Surjective (t.dualTransfer (M := M)) := by
  let e := ((mul R A).compr₂ t).toPerfPair
  intro f
  let g (m : M) := e.symm (f.comp (((lsmul A M).flip m).restrictScalars R))
  have hg (m : M) (a : A) : t (g m * a) = f (a • m) := by
    rw [← mul_apply' (R := R), ← compr₂_apply]
    simp [g, e]
  refine ⟨{ toFun := g
            map_add' := fun x y ↦ t.eq_of_forall_apply_mul_eq
              (IsPerfPair.bijective_left _).injective fun a ↦ by simp [add_mul, hg]
            map_smul' := fun a m ↦ t.eq_of_forall_apply_mul_eq
              (IsPerfPair.bijective_left _).injective fun b ↦ ?_ }, ?_⟩
  · simp only [RingHom.id_apply, smul_eq_mul]
    calc
      t (g (a • m) * b) = f (b • (a • m)) := hg _ _
      _ = f ((b * a) • m) := by rw [mul_smul]
      _ = t (g m * (b * a)) := (hg _ _).symm
      _ = t (a * g m * b) := by ac_rfl
  · ext m
    simpa using hg m 1

/-- Composition with a perfect trace identifies the algebra-valued and base-ring-valued
module duals. In particular this applies to modules over a Gorenstein order that are
free over the base ring, without requiring freeness over the order. -/
def dualTransferEquiv : (M →ₗ[A] A) ≃ₗ[R] (M →ₗ[R] R) :=
  LinearEquiv.ofBijective t.dualTransfer
    ⟨t.dualTransfer_injective (IsPerfPair.bijective_left _).injective,
      t.dualTransfer_surjective⟩

/-- The trace identity characterizing the inverse dual comparison. -/
@[simp]
theorem apply_dualTransferEquiv_symm_apply (f : M →ₗ[R] R) (m : M) :
    t (t.dualTransferEquiv.symm f m) = f m :=
  congrArg (fun l : M →ₗ[R] R ↦ l m) (t.dualTransferEquiv.apply_symm_apply f)

end Semiring

section Exact

variable {R A M N P : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  [AddCommGroup P] [Module A P] [Module R P] [IsScalarTower R A P]
  (t : A →ₗ[R] R) [((mul R A).compr₂ t).IsPerfPair]

end Exact

end LinearMap
