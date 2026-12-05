import OMAStatements.S_mo_436350
import Mathlib

open OMA.S_mo_436350

lemma OMA.combine_eq (N : ℕ) (hN : 0 < N) :
    ∀ l : List ℕ, (∀ a ∈ l, a < N) → combine N l = l.sum % N
  | [], _ => by simp [combine]
  | a :: tail, h => by
    have ih := OMA.combine_eq N hN tail (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a List.mem_cons_self
    have ht : tail.sum % N < N := Nat.mod_lt _ hN
    have key : (a + tail.sum) % N = (a + tail.sum % N) % N := (Nat.add_mod_mod a tail.sum N).symm
    simp only [combine, List.sum_cons, ih]
    by_cases hs : N ≤ a + tail.sum % N
    · rw [if_pos hs, key, Nat.mod_eq_sub_mod hs,
        Nat.mod_eq_of_lt (show a + tail.sum % N - N < N by omega)]
    · rw [if_neg hs, key, Nat.mod_eq_of_lt (show a + tail.sum % N < N by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_436350.main := by
  intro k p hp hc hpr N z hz0 hzN
  have hN1 : N = (List.ofFn p).prod := rfl
  clear_value N
  have hNdef : N = ((List.finRange k).map p).prod := by rw [hN1, List.ofFn_eq_map]
  have hodd : Odd N := by
    rw [hN1, List.prod_ofFn]
    exact Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one (fun i _ => (hpr i).2)
  have hNpos : 0 < N := hodd.pos
  have hlt : ∀ a ∈ List.ofFn (fun i => lookup p hp hc i (z % p i)), a < N := by
    intro a ha
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ha
    rw [hNdef]
    exact Nat.chineseRemainderOfList_lt_prod _ _ _ hc (fun i _ => hp i)
  have hcomb := OMA.combine_eq N hNpos _ hlt
  have hsum : (List.ofFn (fun i => lookup p hp hc i (z % p i))).sum ≡ z [MOD N] := by
    rw [hNdef, Nat.modEq_list_map_prod_iff hc]
    intro j _
    rw [List.sum_ofFn]
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        lookup p hp hc i (z % p i) ≡ (if j = i then z % p i else 0) [MOD p j] := by
      intro i _
      exact (Nat.chineseRemainderOfList (fun j => if j = i then z % p i else 0) p
        (List.finRange k) hc).prop j (List.mem_finRange j)
    refine (Nat.ModEq.sum h1).trans ?_
    rw [Finset.sum_ite_eq Finset.univ j, if_pos (Finset.mem_univ j)]
    exact Nat.mod_modEq z (p j)
  have hfin : combine N (List.ofFn (fun i => lookup p hp hc i (z % p i))) = z := by
    rw [hcomb, hsum, Nat.mod_eq_of_lt hzN]
  rw [hfin]
  obtain ⟨m, hm⟩ := hodd
  omega
