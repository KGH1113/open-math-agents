import OMAStatements.S_oeis_a008780

open OMA.S_oeis_a008780 in
theorem OMA.solution : type_of% @OMA.S_oeis_a008780.main := by
  intro n
  simp [a, p, Nat.choose_succ_succ]
  omega
