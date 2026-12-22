/-
Copyright 2025 The Formal Conjectures Authors.
The statements of the four theorems `Tunnell_*` are from google-deepmind/formal-conjectures,
FormalConjectures/Wikipedia/CongruentNumber.lean (e688457d92e4b8e29c5b1d9929df72c01d00191a),
licensed under Apache 2.0. https://www.apache.org/licenses/LICENSE-2.0
The proofs are new.
-/
import OAI.NumberTheory.BSD.WeakBSD
import TunnellPort.Reduction

/-!
# Tunnell's theorem and its converse

The four statements of Formal Conjectures, with no hypothesis. OpenAI's theorem
`WeierstrassCurve.Affine.Rat.weakBSD` (`openai/math`, PR #10) supplies the hypothesis `WeakBSDOverQ`
of `TunnellPort.Reduction`.
-/

namespace CongruentNumber

theorem weakBSDOverQ : WeakBSDOverQ := @WeierstrassCurve.Affine.Rat.weakBSD

theorem Tunnell_odd (n : ℕ) (hsqf : Squarefree n) (hodd : Odd n) :
    congruentNumber n → 2 * (A n).ncard = (B n).ncard :=
  Conditional.Tunnell_odd weakBSDOverQ n hsqf hodd

theorem Tunnell_even (n : ℕ) (hsqf : Squarefree n) (heven : Even n) :
    congruentNumber n → 2 * (C n).ncard = (D n).ncard :=
  Conditional.Tunnell_even weakBSDOverQ n hsqf heven

theorem Tunnell_odd_converse (n : ℕ) (hsqf : Squarefree n) (hodd : Odd n) :
    2 * (A n).ncard = (B n).ncard → congruentNumber n :=
  Conditional.Tunnell_odd_converse weakBSDOverQ n hsqf hodd

theorem Tunnell_even_converse (n : ℕ) (hsqf : Squarefree n) (heven : Even n) :
    2 * (C n).ncard = (D n).ncard → congruentNumber n :=
  Conditional.Tunnell_even_converse weakBSDOverQ n hsqf heven

end CongruentNumber
