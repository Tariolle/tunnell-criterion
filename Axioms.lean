import TunnellPort.Unconditional

/-!
Lists the axioms the four theorems use. Run with `lake env lean Axioms.lean`; expected:
`propext`, `Classical.choice` and `Quot.sound`. The four are paired so that the whole proof is
searched once instead of four times.
-/

open CongruentNumber

set_option linter.defProp false in
/-- The four theorems together. -/
def allFour :=
  And.intro @Tunnell_odd (And.intro @Tunnell_even
    (And.intro @Tunnell_odd_converse @Tunnell_even_converse))

#check @Tunnell_odd
#check @Tunnell_even
#check @Tunnell_odd_converse
#check @Tunnell_even_converse
#print axioms allFour
