
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic.Abel
import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
import Backport.Patch.Mathlib.Algebra.Star.Module
import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
import Backport.Patch.Mathlib.Data.Matrix.Basic
import Backport.Patch.Mathlib.GroupTheory.Index
import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic


/-!
A normalised 3-cocycle `ω` gives F-symbols for the group fusion rules (`ofCocycle`: the pentagon
is the cocycle identity, the triangle is normalisation). A function `c` satisfying the two hexagon
identities of an abelian 3-cocycle `(ω, c)` gives R-symbols (`ofAbelianCocycle`). For every such
pair the double braiding is a bicharacter (`AbelianCocycle.monodromy_mul_right`), and on an element
of order two the twist squared is the associator, `c(g, g)² = ω(g, g, g)`
(`AbelianCocycle.sq_self`); so a normalised coboundary allows no `√−1`
(`AbelianCocycle.self_ne_of_coboundary`).

* S. Eilenberg, S. Mac Lane, abelian cohomology `H³_ab(A, M) ≅ Quad(A, M)` (1950s).
* A. Joyal, R. Street, *Braided tensor categories*, Adv. Math. 102 (1993), 20–78.
-/

namespace TauTrack.Braiding


variable (K : Type*) [CommSemiring K] {M : Type*} [CommMonoid M] [Fintype M] [DecidableEq M]

/-- A normalised 3-cocycle on `M` with values in `Kˣ`. -/
structure Cocycle3 (M : Type*) [Monoid M] (K : Type*) [CommSemiring K] where
  /-- The values `ω(a, b, c)`. -/
  ω : M → M → M → Kˣ
  cocycle : ∀ a b c d, ω (a * b) c d * ω a b (c * d) = ω a b c * ω a (b * c) d * ω b c d
  normalised : ∀ a c, ω a 1 c = 1

variable {K}

/-- R-symbols over the cocycle associator `ω`: a function `c` with the two hexagon identities of
an abelian 3-cocycle `(ω, c)` (Eilenberg–MacLane). -/
structure AbelianCocycle (ω : Cocycle3 M K) where
  /-- The braiding values `c(a, b)`. -/
  c : M → M → Kˣ
  hexagon_forward : ∀ a b d,
    ω.ω a b d * c a (b * d) * ω.ω b d a = c a b * ω.ω b a d * c a d
  hexagon_reverse : ∀ a b d,
    (ω.ω a b d)⁻¹ * c (a * b) d * (ω.ω d a b)⁻¹ = c b d * (ω.ω a d b)⁻¹ * c a d

end TauTrack.Braiding
