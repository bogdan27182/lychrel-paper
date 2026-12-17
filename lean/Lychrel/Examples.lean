import Lychrel.LastGain

/-!
# Worked examples from the paper

These evaluate the definitions on examples from Section 1, to confirm that
`R`, `IsPal` and `len` mean what the paper means.
-/

namespace Lychrel

/-- `59 ↦ 154 ↦ 605 ↦ 1111` (Section 1). -/
example : R 10 59 = 154 ∧ R 10 154 = 605 ∧ R 10 605 = 1111 ∧ R 10 1010 = 1111 := by
  norm_num [R, rev, Nat.ofDigits_cons]

/-- The longest history of `1111` has eight steps, starting at `1`. -/
example : (R 10)^[8] 1 = 1111 := by
  norm_num [R, rev, Nat.ofDigits_cons, Function.iterate_succ_apply']

end Lychrel
