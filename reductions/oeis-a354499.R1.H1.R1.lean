import OMAReductions.R_oeis_a354499_R1

-- Reduction oeis-a354499.R1.H1.R1 of step oeis-a354499.R1.H1
-- Credit: @KGH1113

namespace OMA.R_oeis_a354499_R1_H1_R1

open OMA.S_oeis_a354499

/-- A prime divisor can appear at an odd square no larger than p² exactly
when -2n is a square modulo the odd prime p. The odd representative of a
root is either its least representative or the negative of that representative. -/
theorem root_iff_hit (n p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    IsSquare (-(2*(n : ZMod p))) ↔
    ∃ k : ℕ, 2*k+1 ≤ p ∧ p ∣ (2*k+1)^2 + 2*n := by
  let _ : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨x,hx⟩
    have pick : ∃ y : ℕ, Odd y ∧ y ≤ p ∧ (y : ZMod p)^2 = x^2 := by
      by_cases h : Odd x.val
      · exact ⟨x.val,h,x.val_lt.le,by rw [ZMod.natCast_zmod_val]⟩
      · refine ⟨p-x.val, ?_, Nat.sub_le _ _, ?_⟩
        · have h1 := hp.odd_of_ne_two hodd
          rw [Nat.odd_iff] at h1 h ⊢
          have := x.val_lt
          omega
        · rw [Nat.cast_sub x.val_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
          ring
    obtain ⟨_,⟨k,rfl⟩,hle,hsq⟩ := pick
    refine ⟨k,hle,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
    push_cast at hsq ⊢
    rw [hsq, pow_two, ← hx]
    ring
  · rintro ⟨k,_,h⟩
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at hzero
    exact ⟨2*(k : ZMod p)+1,by linear_combination -hzero⟩

/-- A long run forces one quadratic nonresidue at every odd prime small
enough to see all squares, provided the first term exceeds that prime. -/
theorem run_nonresidue (n L p : ℕ) (run : L ≤ a n) (hp : p.Prime) (odd : p ≠ 2)
    (size : p < 2*L) (first : p < 1+2*n) : ¬ IsSquare (-(2*(n : ZMod p))) := by
  intro hs
  obtain ⟨k,hk,hd⟩ := (root_iff_hit n p hp odd).mp hs
  have prime : ((2*k+1)^2+2*n).Prime := by
    by_contra hc
    have bound : a n ≤ k := Nat.sInf_le hc
    omega
  rcases prime.eq_one_or_self_of_dvd p hd with h | h
  · exact hp.ne_one h
  · nlinarith [Nat.zero_le k, Nat.zero_le (k*k)]

/-- For these small values a divisor may equal a prime term. Check the
boundary directly before applying the strict-inequality argument. -/
theorem small_input (n : ℕ) (hn : n < 19) : a n ≤ 18 := by
  have table : ∀ i : Fin 19, ∃ j : Fin 19,
      ¬ ((2*j.val+1)^2+2*i.val).Prime := by decide +kernel
  obtain ⟨j,hj⟩ := table ⟨n,hn⟩
  have h : a n ≤ j.val := Nat.sInf_le hj
  omega

/-- Every term lies in the prime class 1 modulo 4 when n is even. -/
def H1 : Prop := ∀ n : ℕ, 19 ≤ n → Even n →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 37 → ¬ IsSquare (-(2*(n : ZMod p)))) →
    ∃ k : ℕ, k ≤ 18 ∧ ¬ ((2*k+1)^2+2*n).Prime

/-- Every term lies in the prime class 3 modulo 4 when n is odd. -/
def H2 : Prop := ∀ n : ℕ, 19 ≤ n → Odd n →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 37 → ¬ IsSquare (-(2*(n : ZMod p)))) →
    ∃ k : ℕ, k ≤ 18 ∧ ¬ ((2*k+1)^2+2*n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a354499_R1.H1 := by
  intro he ho n _
  by_cases hsmall : n < 19
  · exact small_input n hsmall
  by_contra! h
  have sieve (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (hle : p ≤ 37) :=
    run_nonresidue n 19 p (by omega) hp hodd (by omega) (by omega)
  obtain ⟨k,hk,hc⟩ := (Nat.even_or_odd n).elim
    (fun e => he n (by omega) e sieve) (fun o => ho n (by omega) o sieve)
  have : a n ≤ k := Nat.sInf_le hc
  omega

end OMA.R_oeis_a354499_R1_H1_R1
