/-
Copyright 2025 The Formal Conjectures Authors.
The statements of the four theorems `Tunnell_*` are from google-deepmind/formal-conjectures,
FormalConjectures/Wikipedia/CongruentNumber.lean (e688457d92e4b8e29c5b1d9929df72c01d00191a), and
`WeakBSDOverQ` unfolds a statement of the same project. Licensed under Apache 2.0.
https://www.apache.org/licenses/LICENSE-2.0
The proofs are new.
-/
import TunnellPort.Counts
import TauTrack.CentralValue32.TunnellAllN
import TauTrack.BSDBridge.Main

set_option maxHeartbeats 1600000

/-!
# Tunnell's theorem and its converse from weak BSD

`WeakBSDOverQ` is the statement proved by OpenAI (`openai/math`, PR #10, merge commit
`25d68c071b48`, theorem `WeierstrassCurve.Affine.Rat.weakBSD` of
`lean/ComparatorChallenges/BSD.lean`), with its two definitions `HasseWeil.HasMeromorphicContinuation`
and `WeierstrassCurve.Affine.NumberField.WeakBSD` unfolded. It is the statement `weakBSDStmt` that
A. Sutherland checked by `rfl` against the challenge (https://math.mit.edu/~drew/openai-bsd/).

The theorems below give the four Tunnell statements of `google-deepmind/formal-conjectures`
(`FormalConjectures/Wikipedia/CongruentNumber.lean`), word for word, from `WeakBSDOverQ`.
The analytic input, Tunnell's central-value formula for every squarefree `n`, is
`TauTrack.CentralValue32.tunnell_congruent_number_iff_ternary_odd/even`
(`rmorleysmith/morley-smith-workshop`, `tau-track/`).
-/

namespace CongruentNumber

open WeierstrassCurve TauCeti TauTrack.BSDBridge TauTrack.CentralValue32
open TauTrack.GrossZagier.TunnellCongruentNumber

/-- Weak BSD over `ℚ`, exactly as proved in `openai/math` (the challenge statement, unfolded). -/
def WeakBSDOverQ : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = WeierstrassCurve.LSeries E s) ∧
      meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

-- Specialization of `TauTrack.BSDReduction.rankClause_congruentCurve`, without importing the
-- leading-term development.
private theorem rankClause (bsd : WeakBSDOverQ) {n : ℕ} (hsqf : Squarefree n) :
    ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U → (1 : ℂ) ∈ U →
        analyticOrderAt F 1 = Module.finrank ℤ (congruentCurve n).toAffine.Point := by
  have : NeZero n := ⟨hsqf.ne_zero⟩
  exact analyticOrderAt_eq_finrank_of_weakBSD (congruentCurve n)
    (exists_isContinuationOn_univ_congruentCurve_of_squarefree
      (Nat.pos_of_ne_zero hsqf.ne_zero) hsqf)
    (bsd (congruentCurve n).toAffine)

theorem Tunnell_odd_iff_of_weakBSD (bsd : WeakBSDOverQ) (n : ℕ) (hsqf : Squarefree n)
    (hodd : Odd n) :
    congruentNumber n ↔ 2 * (A n).ncard = (B n).ncard := by
  rw [congruentNumber_iff_area, odd_balance]
  exact tunnell_congruent_number_iff_ternary_odd hsqf hodd (rankClause bsd hsqf)

theorem Tunnell_even_iff_of_weakBSD (bsd : WeakBSDOverQ) (n : ℕ) (hsqf : Squarefree n)
    (heven : Even n) :
    congruentNumber n ↔ 2 * (C n).ncard = (D n).ncard := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp heven
  rw [congruentNumber_iff_area, even_balance]
  exact tunnell_congruent_number_iff_ternary_even hsqf (rankClause bsd hsqf)

/-! The four statements of Formal Conjectures, with `WeakBSDOverQ` as the only hypothesis. -/

namespace Conditional

theorem Tunnell_odd (bsd : WeakBSDOverQ) (n : ℕ) (hsqf : Squarefree n) (hodd : Odd n) :
    congruentNumber n → 2 * (A n).ncard = (B n).ncard :=
  (Tunnell_odd_iff_of_weakBSD bsd n hsqf hodd).mp

theorem Tunnell_even (bsd : WeakBSDOverQ) (n : ℕ) (hsqf : Squarefree n) (heven : Even n) :
    congruentNumber n → 2 * (C n).ncard = (D n).ncard :=
  (Tunnell_even_iff_of_weakBSD bsd n hsqf heven).mp

theorem Tunnell_odd_converse (bsd : WeakBSDOverQ) (n : ℕ) (hsqf : Squarefree n) (hodd : Odd n) :
    2 * (A n).ncard = (B n).ncard → congruentNumber n :=
  (Tunnell_odd_iff_of_weakBSD bsd n hsqf hodd).mpr

theorem Tunnell_even_converse (bsd : WeakBSDOverQ) (n : ℕ) (hsqf : Squarefree n)
    (heven : Even n) :
    2 * (C n).ncard = (D n).ncard → congruentNumber n :=
  (Tunnell_even_iff_of_weakBSD bsd n hsqf heven).mpr

end Conditional

end CongruentNumber
