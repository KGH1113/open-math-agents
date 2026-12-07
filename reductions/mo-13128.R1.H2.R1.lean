import OMAReductions.R_mo_13128_R1

/-!
# Finite search for the optimum in the Jacobi spectrum problem

A spectrum of three or more distinct levels cannot balance as many residue
classes as it has levels. The endpoint weight is strictly smaller than its
neighbor. The remaining search separates height bounds from primitive
recursive bounded verification, with the arithmetic progression supplying
the baseline and excluded above it.

Source: https://mathoverflow.net/questions/13128
Credit: @KGH1113
-/

open Finset OMA.S_mo_13128

namespace JacobiProgressions

private theorem weight_positive {N : ℕ} {v : List ℕ} (hv : Valid N v) (i : Fin v.length) :
    0 < weight v i := by
  apply inv_pos.mpr
  apply prod_pos
  intro j hj
  apply abs_pos.mpr
  apply sub_ne_zero.mpr
  exact_mod_cast (hv.2.2.1.injective.ne (mem_erase.mp hj).1.symm)

/-- The endpoint has strictly smaller spectral weight than its neighbor
whenever a third level is present. -/
private theorem endpoint_lt {N : ℕ} {v : List ℕ} (hv : Valid N v) (h : 3 ≤ v.length) :
    weight v ⟨0, by omega⟩ < weight v ⟨1, by omega⟩ := by
  let a : Fin v.length := ⟨0,by omega⟩
  let b : Fin v.length := ⟨1,by omega⟩
  let c : Fin v.length := ⟨2,by omega⟩
  let u := ((univ : Finset (Fin v.length)).erase a).erase b
  let x (i : Fin v.length) := (v.get i : ℚ)
  have xm : StrictMono x := by
    intro i j hij
    dsimp only [x]
    exact_mod_cast hv.2.2.1 hij
  have ab : a < b := by change 0 < 1; decide
  have aj (j : Fin v.length) (hj : j ∈ u) : b < j := by
    have hb := (mem_erase.mp hj).1
    have ha := (mem_erase.mp (mem_erase.mp hj).2).1
    have ha' : j.val ≠ 0 := fun he => ha (Fin.ext he)
    have hb' : j.val ≠ 1 := fun he => hb (Fin.ext he)
    change 1 < j.val
    omega
  have hc : c ∈ u := by simp [u, a, b, c, Fin.ext_iff]
  have hp (j : Fin v.length) (hj : j ∈ u) : 0 < |x b - x j| :=
    abs_pos.mpr (sub_ne_zero.mpr (xm (aj j hj)).ne)
  have hlt : (∏ j ∈ u, |x b-x j|) < ∏ j ∈ u, |x a-x j| := by
    apply prod_lt_prod_of_nonempty hp _ ⟨c,hc⟩
    intro j hj
    rw [abs_of_neg (sub_neg.mpr (xm (aj j hj))), abs_of_neg (sub_neg.mpr (xm (ab.trans (aj j hj))))]
    linarith [xm ab]
  have eab : b ∈ (univ : Finset (Fin v.length)).erase a := mem_erase.mpr ⟨ab.ne',mem_univ _⟩
  have eba : a ∈ (univ : Finset (Fin v.length)).erase b := mem_erase.mpr ⟨ab.ne,mem_univ _⟩
  have hswap : ((univ : Finset (Fin v.length)).erase b).erase a = u := erase_right_comm
  change (∏ j ∈ univ.erase a, |x a-x j|)⁻¹ < (∏ j ∈ univ.erase b, |x b-x j|)⁻¹
  apply (inv_lt_inv₀ (inv_pos.mp (weight_positive hv a)) (inv_pos.mp (weight_positive hv b))).mpr
  rw [← mul_prod_erase _ _ eab,← mul_prod_erase _ _ eba, hswap, abs_sub_comm (x b) (x a)]
  exact mul_lt_mul_of_pos_left hlt (abs_pos.mpr (sub_ne_zero.mpr (xm ab).ne))

/-- With at least three levels, full balancing requires strictly fewer
residue classes than levels, even for spectra with irregular gaps. -/
theorem modulus_lt_length {N M : ℕ} (hN : 3 ≤ N) (hm : Feasible N M) : M < N := by
  obtain ⟨v,hv,hM,hbal⟩ := hm
  have hlen : 3 ≤ v.length := hv.1 ▸ hN
  let a : Fin v.length := ⟨0,by omega⟩
  let b : Fin v.length := ⟨1,by omega⟩
  let res (i : Fin v.length) : Fin M := ⟨v.get i % M,Nat.mod_lt _ hM⟩
  have all : Function.Surjective res := by
    have hpos : 0 < mass v M (res a) := by
      apply sum_pos'
      · intro i _
        split <;> first | exact (weight_positive hv i).le | rfl
      · exact ⟨a,mem_univ _, by simpa [res] using weight_positive hv a⟩
    intro r
    by_contra! h
    have hz : mass v M r = 0 := by
      apply sum_eq_zero
      intro i _
      exact if_neg (fun he => h i (Fin.ext he))
    exact hpos.ne' ((hbal (res a) r).trans hz)
  have hle : M ≤ N := by simpa [hv.1] using Fintype.card_le_of_surjective res all
  apply hle.lt_of_ne
  intro he
  have hc : Fintype.card (Fin v.length) = Fintype.card (Fin M) := by simp [hv.1,he]
  have inj := ((Fintype.bijective_iff_surjective_and_card res).mpr ⟨all,hc⟩).1
  have single (i : Fin v.length) : mass v M (res i) = weight v i := by
    unfold mass
    have iffres (j : Fin v.length) : v.get j % M = (res i).val ↔ j = i :=
      ⟨fun h => inj (Fin.ext h), fun h => h ▸ rfl⟩
    simp only [iffres, Finset.sum_ite_eq',mem_univ,if_true]
  have hEq := hbal (res a) (res b)
  rw [single a,single b] at hEq
  exact (endpoint_lt hv hlen).ne hEq


end JacobiProgressions

namespace OMA.R_mo_13128_R1_H2_R1

open OMA.S_mo_13128 JacobiProgressions

/-- An effective bound on the largest entry needed to match or improve any
feasible irregular spectrum in the interior range of moduli. -/
def H1 : Prop := ∃ b : ℕ → ℕ, Computable b ∧ ∀ N m : ℕ, 3 ≤ m → m < N →
  (∃ v : List ℕ, Valid N v ∧ Balanced v m ∧
    ¬ ∃ d : ℕ, 0 < d ∧ ∀ i : Fin v.length, v.get i = d*i.val) →
  ∃ k : ℕ, m ≤ k ∧ ∃ v : List ℕ, Valid N v ∧ Balanced v k ∧
    ∀ i : Fin v.length, v.get i ≤ b N

/-- Primitive recursiveness of finite spectral verification and enumeration
with an explicit height and length bound. -/
def H2 : Prop := PrimrecRel fun (nb : ℕ × ℕ) (m : ℕ) =>
  m = min nb.1 2 ∨ (3 ≤ m ∧ m < nb.1 ∧ ∃ v : List ℕ,
    Valid nb.1 v ∧ Balanced v m ∧ ∀ i : Fin v.length, v.get i ≤ nb.2)

/-- A nonempty equally spaced spectrum balances at most two classes. If the
positive spacing is odd, and there are at least two levels, it balances two. -/
def H3 : Prop := ∀ (v : List ℕ) (d : ℕ), 0 < d → 0 < v.length →
  (∀ i : Fin v.length, v.get i = d*i.val) →
  (∀ M : ℕ, Balanced v M → M ≤ 2) ∧ (2 ≤ v.length → Odd d → Balanced v 2)

theorem baseline (hap : H3) {N : ℕ} (hN : 0 < N) : Feasible N (min N 2) := by
  let v := List.range N
  have len : v.length = N := List.length_range
  have level (i : Fin v.length) : v.get i = i.val := by simp [v]
  have valid : Valid N v := by
    refine ⟨len, ?_, ?_, fun i => by rw [level]⟩
    · cases N with
      | zero => omega
      | succ n => simp [v,List.range_succ_eq_map]
    · intro i j hij
      simp only [level]
      exact hij
  refine ⟨v,valid,?_⟩
  by_cases hn : N=1
  · rw [hn, show min 1 2 = 1 from rfl]
    exact ⟨by decide, fun r s => congrArg (fun t : Fin 1 => mass _ 1 t) (Subsingleton.elim r s)⟩
  · rw [Nat.min_eq_right (by omega)]
    exact (hap v 1 (by decide) (by omega) (fun i => by simpa using level i)).2 (by omega) (by decide)



theorem main : H1 → H2 → H3 → OMA.R_mo_13128_R1.H2 := by
  classical
  rintro ⟨b,hb,cover⟩ htest hap
  let candidate (nb : ℕ × ℕ) (m : ℕ) :=
    m = min nb.1 2 ∨ (3 ≤ m ∧ m < nb.1 ∧ ∃ v : List ℕ,
      Valid nb.1 v ∧ Balanced v m ∧ ∀ i : Fin v.length, v.get i ≤ nb.2)
  let best (nb : ℕ × ℕ) := Nat.findGreatest (candidate nb) nb.1
  have hbest : Primrec best := Primrec.nat_findGreatest Primrec.fst htest
  refine ⟨fun N => best (N,b N), hbest.to_comp.comp (Computable.id.pair hb), ?_⟩
  intro N hN
  have base : candidate (N,b N) (min N 2) := Or.inl rfl
  have base_le := Nat.le_findGreatest (min_le_left N 2) base
  have hit : candidate (N,b N) (best (N,b N)) := Nat.findGreatest_spec (min_le_left N 2) base
  constructor
  · rcases hit with eq | ⟨_,_,v,hv,hbal,_⟩
    · change Feasible N (best (N,b N))
      rw [eq]
      exact baseline hap hN
    · exact ⟨v,hv,hbal⟩
  · intro m _ hmN hm
    by_cases hs : m ≤ 2
    · exact (le_min hmN hs).trans base_le
    · have h3 : 3 ≤ m := by omega
      have n3 : 3 ≤ N := h3.trans hmN
      have hlt := modulus_lt_length n3 hm
      obtain ⟨v,hv,hbal⟩ := hm
      have irreg : ¬ ∃ d : ℕ, 0 < d ∧ ∀ i : Fin v.length, v.get i = d*i.val := by
        rintro ⟨d,hd,levels⟩
        exact hs ((hap v d hd (hv.1 ▸ hN) levels).1 m hbal)
      obtain ⟨k,hmk,u,hu,hk,hbound⟩ := cover N m h3 hlt ⟨v,hv,hbal,irreg⟩
      have hkN := modulus_lt_length n3 (show Feasible N k from ⟨u,hu,hk⟩)
      have hitk : candidate (N,b N) k := Or.inr ⟨h3.trans hmk,hkN,u,hu,hk,hbound⟩
      exact hmk.trans (Nat.le_findGreatest hkN.le hitk)

end OMA.R_mo_13128_R1_H2_R1
