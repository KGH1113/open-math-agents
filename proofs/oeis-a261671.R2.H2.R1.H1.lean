import OMAReductions.R_oeis_a261671_R2_H2_R1

-- Credit: @KGH1113
namespace ShortParityWord

private abbrev coefficients (w : List Bool) : ℕ × ℕ :=
  w.foldr (fun b (s : ℕ × ℕ) => if b then (3*s.1, s.1+2*s.2) else (s.1, 2*s.2)) (1, 0)

/-- Each odd step contributes a factor three, and each even step can double the offset. -/
private theorem envelope (w : List Bool) :
    ∃ k l : ℕ, k + l = w.length ∧ (coefficients w).1 = 3^k ∧
      (coefficients w).2 ≤ 2^l * 3^k := by
  induction w with
  | nil => exact ⟨0, 0, rfl, rfl, by decide⟩
  | cons bit w ih =>
    obtain ⟨k, l, hl, ha, hb⟩ := ih
    cases bit
    · refine ⟨k, l+1, by simp [← hl]; omega, ha, ?_⟩
      change 2 * (coefficients w).2 ≤ 2^(l+1) * 3^k
      rw [pow_succ]
      linarith
    · refine ⟨k+1, l, by simp [← hl]; omega, ?_, ?_⟩
      · change 3 * (coefficients w).1 = 3^(k+1)
        rw [ha, pow_succ, Nat.mul_comm]
      · change (coefficients w).1 + 2 * (coefficients w).2 ≤ 2^l * 3^(k+1)
        have hlo : 1 ≤ 2^l := Nat.one_le_pow _ _ (by decide)
        rw [ha, pow_succ]
        nlinarith [Nat.mul_le_mul_right (3^k) hlo]

private def shortcut (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3*x-1)/2

/-- The affine equation recovers the parity of the first step, hence the whole orbit. -/
private theorem orbit (w : List Bool) (x y : ℕ)
    (h : 2^w.length*y + (coefficients w).2 = (coefficients w).1*x) :
    shortcut^[w.length] x = y := by
  induction w generalizing x with
  | nil => simpa [coefficients] using h.symm
  | cons bit w ih =>
    obtain ⟨k, _, _, ha, _⟩ := envelope w
    have oddA : (coefficients w).1 % 2 = 1 := by
      rw [ha, Nat.pow_mod]; simp
    rw [List.length_cons, Function.iterate_succ_apply]
    apply ih
    cases bit
    · change 2^(w.length+1)*y + 2*(coefficients w).2 = (coefficients w).1*x at h
      rw [pow_succ] at h
      have e : x % 2 = 0 := by
        have he := congrArg (· % 2) h
        simpa [Nat.add_mod, Nat.mul_mod, oddA] using he.symm
      have hx : 2*shortcut x = x := by simp [shortcut, e]; omega
      nlinarith [congrArg (fun z => (coefficients w).1 * z) hx]
    · change 2^(w.length+1)*y + ((coefficients w).1 + 2*(coefficients w).2) =
          3*(coefficients w).1*x at h
      rw [pow_succ] at h
      have e : x % 2 = 1 := by
        have he := congrArg (· % 2) h
        simpa [Nat.add_mod, Nat.mul_mod, oddA] using he.symm
      have hx : 2*shortcut x + 1 = 3*x := by
        have he : x % 2 ≠ 0 := by omega
        simp [shortcut, he]; omega
      nlinarith [congrArg (fun z => (coefficients w).1 * z) hx]

private def avoids (x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, y => let z := shortcut y
              (z != x) && avoids x n z

private theorem avoids_spec {x n y : ℕ} (h : avoids x n y = true) {j : ℕ}
    (hp : 0 < j) (hj : j ≤ n) : shortcut^[j] y ≠ x := by
  induction n generalizing j y with
  | zero => omega
  | succ n ih =>
    obtain ⟨hne, hr⟩ := Bool.and_eq_true_iff.mp h
    cases j with
    | zero => omega
    | succ j =>
      rw [Function.iterate_succ_apply]
      cases j with
      | zero => exact bne_iff_ne.mp hne
      | succ k => exact ih hr (by omega) (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem small_table :
    ∀ i j : Fin 100, 136 < 100*i.val+j.val →
      avoids (100*i.val+j.val) 24 (100*i.val+j.val) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem ratios : ∀ k l : Fin 25, 0 < k.val+l.val → k.val+l.val ≤ 24 →
    2^(k.val+l.val) ≠ 3^k.val ∧
    (2^(k.val+l.val) < 3^k.val →
      2^l.val * 3^k.val < 10000 * (3^k.val - 2^(k.val+l.val))) := by decide

/-- The upper bound is attained on the 11-step cycle starting from 136. -/
private theorem bound (w : List Bool) (hw : w ≠ []) (hl : w.length ≤ 24)
    (x : ℕ) (hx : 0 < x)
    (h : 2^w.length*x + (coefficients w).2 = (coefficients w).1*x) : x ≤ 136 := by
  obtain ⟨k, l, hlen, ha, hb⟩ := envelope w
  have hn : 0 < w.length := List.length_pos_iff.mpr hw
  obtain ⟨hne, hratio⟩ := ratios ⟨k, by omega⟩ ⟨l, by omega⟩ (by simpa [hlen]) (by simpa [hlen])
  change 2^(k+l) ≠ 3^k at hne
  change 2^(k+l) < 3^k → 2^l*3^k < 10000*(3^k - 2^(k+l)) at hratio
  rw [hlen] at hne hratio
  have heq := h
  rw [ha] at heq
  have hlt : 2^w.length < 3^k := by
    refine lt_of_le_of_ne ?_ hne
    exact Nat.le_of_mul_le_mul_right (show 2^w.length*x ≤ 3^k*x by omega) hx
  have hlim := hratio hlt
  have hsub := Nat.sub_add_cancel hlt.le
  have hsmall : x < 10000 := by
    by_contra! hbig
    have hprod := Nat.mul_le_mul_right (3^k - 2^w.length) hbig
    nlinarith [congrArg (fun t : ℕ => t*x) hsub]
  by_contra! hbig
  let i : Fin 100 := ⟨x/100, by omega⟩
  let j : Fin 100 := ⟨x%100, Nat.mod_lt _ (by decide)⟩
  have hij : 100*i.val + j.val = x := by dsimp [i, j]; omega
  have tab := small_table i j (by simpa [hij] using hbig)
  rw [hij] at tab
  exact avoids_spec tab hn hl (orbit w x x h)

end ShortParityWord

theorem OMA.solution : OMA.R_oeis_a261671_R2_H2_R1.H1 := by
  intro w hw hl x hx c h
  exact (ShortParityWord.bound w hw hl x hx h).trans (by decide)
