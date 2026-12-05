import OMAStatements.S_oeis_a000364

open OMA.S_oeis_a000364

/- The published counterexample is modulus 27. Verify the recurrence once on a
finite table, then compare terms 1 and 19 for every divisor of the proposed period.
https://www.trureturing.org/research/oeis-a000364-secant-number-pure-period-refutation/ -/
private def rows : ℕ → List ℤ
  | 0 => [1]
  | n+1 => let xs := rows n
           (∑ j : Fin (n+1), (-1:ℤ)^(j.val+2) *
             (Nat.fast_choose (2*(n+1)) (2*(j.val+1)) : ℤ) * xs.getD j.val 0) :: xs

private def entry (n : ℕ) := (rows n).getD 0 0

private theorem table (n : ℕ) (hn : n < 20) : secantNumber n = entry n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [secantNumber]; rfl
    | succ n =>
      have rows : ∀ i : Fin 19, entry (i.val + 1) = ∑ j : Fin (i.val+1),
          (-1 : ℤ)^(j.val+2) * ((2*(i.val+1)).choose (2*(j.val+1)) : ℤ) *
          entry (i.val-j.val) := by
        rw [Nat.choose_eq_fast_choose]
        decide +kernel
      rw [secantNumber, rows ⟨n,by omega⟩]
      exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (ih _ (by omega) (by omega))

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a000364.main) := by
  intro h
  obtain ⟨p, _, hd, period⟩ := h 27 (by decide)
  rw [show Nat.totient 27 = 18 by decide] at hd
  obtain ⟨q,hq⟩ := hd
  have shifts (k : ℕ) : Int.ModEq 27 (secantNumber (1+p*k)) (secantNumber 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (period _ (by omega)).trans ih
  have bad := shifts q
  rw [← hq, table 19 (by decide), table 1 (by decide)] at bad
  exact (by decide : ¬ Int.ModEq 27 (entry 19) (entry 1)) bad
