import OMAReductions.R_oeis_a069581_R1_H2_R1
import Mathlib

open OMA.S_oeis_a069581

private lemma sInf_odd_unit (d : ℕ) (hd : Odd d) (hdpos : 1 ≤ d) :
    sInf {x : ℕ | Odd x ∧ (1 : ℚ) / (x : ℚ) ≤ (1 : ℚ) / (d : ℚ)} = d := by
  let S : Set ℕ := {x : ℕ | Odd x ∧ (1 : ℚ) / (x : ℚ) ≤ (1 : ℚ) / (d : ℚ)}
  have hdmem : d ∈ S := ⟨hd, le_rfl⟩
  apply le_antisymm (Nat.sInf_le hdmem)
  apply le_csInf ⟨d, hdmem⟩
  intro x ⟨hxodd, hle⟩
  have hxpos : (0 : ℚ) < (x : ℚ) := by
    obtain ⟨k, rfl⟩ := hxodd
    positivity
  have hdqpos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have hle' : (d : ℚ) ≤ (x : ℚ) := by
    rw [one_div_le_one_div hxpos hdqpos] at hle
    exact hle
  exact_mod_cast hle'

theorem OMA.solution : OMA.R_oeis_a069581_R1_H2_R1.H1 := by
  constructor
  · intro m n hodd hm1 hmn ⟨d, hnd⟩
    have hdpos : 1 ≤ d := by
      by_contra h
      have hd0 : d = 0 := by omega
      subst hd0; omega
    have hdodd : Odd d := by
      rcases (Nat.even_or_odd d) with hev | hod
      · exfalso
        rcases hev with ⟨r, rfl⟩
        rcases hodd with ⟨s, hs⟩
        have hpar := congrArg (· % 2) hnd
        rw [hs, show m * (r + r) = 2 * (m * r) by ring] at hpar
        omega
      · exact hod
    have hq : (m : ℚ) / (n : ℚ) = (1 : ℚ) / (d : ℚ) := by
      rw [hnd, Nat.cast_mul]
      have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      field_simp [hm0]
    simp only [Function.iterate_one, oddGreedyStep, hq]
    have hnotle : ¬ ((1 : ℚ) / (d : ℚ) ≤ 0) := by
      have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
      linarith [one_div_pos.mpr hdq]
    rw [if_neg hnotle, sInf_odd_unit d hdodd hdpos, sub_self]
  · have hs1 : sInf {x : ℕ | Odd x ∧ (1 : ℚ) / (x : ℚ) ≤ (2 : ℚ) / 3} = 3 := by
      let S : Set ℕ := {x : ℕ | Odd x ∧ (1 : ℚ) / (x : ℚ) ≤ (2 : ℚ) / 3}
      have h3 : (3 : ℕ) ∈ S := ⟨⟨1, by ring⟩, by norm_num⟩
      apply le_antisymm (Nat.sInf_le h3)
      apply le_csInf ⟨3, h3⟩
      intro x hx
      rcases hx with ⟨hxodd, hle⟩
      obtain ⟨k, rfl⟩ := hxodd
      by_cases hk : k = 0
      · subst hk; norm_num at hle
      · omega
    have hs2 : sInf {x : ℕ | Odd x ∧ (1 : ℚ) / (x : ℚ) ≤ (1 : ℚ) / 3} = 3 := by
      simpa using sInf_odd_unit 3 ⟨1, by ring⟩ (by decide)
    have hstep1 : oddGreedyStep ((2 : ℚ) / (3 : ℚ)) = (1 : ℚ) / (3 : ℚ) := by
      unfold oddGreedyStep
      have hnot : ¬ ((2 : ℚ) / (3 : ℚ) ≤ 0) := by norm_num
      rw [if_neg hnot]
      have hs1' : sInf {d : ℕ | Odd d ∧ (1 : ℚ) / (d : ℚ) ≤ (2 : ℚ) / (3 : ℚ)} = 3 := hs1
      rw [hs1']
      norm_num
    have hstep2 : oddGreedyStep ((1 : ℚ) / (3 : ℚ)) = 0 := by
      unfold oddGreedyStep
      have hnot : ¬ ((1 : ℚ) / (3 : ℚ) ≤ 0) := by norm_num
      rw [if_neg hnot]
      have hs2' : sInf {d : ℕ | Odd d ∧ (1 : ℚ) / (d : ℚ) ≤ (1 : ℚ) / (3 : ℚ)} = 3 := hs2
      rw [hs2']
      norm_num
    change oddGreedyStep (oddGreedyStep ((2 : ℚ) / (3 : ℚ))) = 0
    rw [hstep1, hstep2]
