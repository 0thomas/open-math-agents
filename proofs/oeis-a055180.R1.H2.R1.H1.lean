import OMAReductions.R_oeis_a055180_R1_H2_R1
import Mathlib

open OMA.S_oeis_a055180

private lemma count_flatMap_ge_one (v : ℕ) (f : ℕ → ℕ) :
    ∀ (l : List ℕ), v ∈ l → 1 ≤ (l.flatMap (fun x => [x, f x])).count v
  | [], h => nomatch h
  | x :: xs, h => by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.count_cons]
      rcases List.mem_cons.mp h with rfl | hxs
      · simp
      · have ih := count_flatMap_ge_one v f xs hxs
        omega

private lemma stage_count_step_ge {k v : ℕ} (hv : v ∈ stage k) :
    (stage k).count v + 1 ≤ (stage (k + 1)).count v := by
  have hmem : v ∈ (stage k).eraseDups := (List.mem_eraseDups).mpr hv
  have hnext : 1 ≤ (nextSegment (stage k)).count v :=
    count_flatMap_ge_one v (fun x => (stage k).count x) (stage k).eraseDups hmem
  rw [stage, List.count_append]
  omega

private lemma stage_mem_add (K v : ℕ) (hv : v ∈ stage K) :
    ∀ d : ℕ, v ∈ stage (K + d) ∧ (stage K).count v + d ≤ (stage (K + d)).count v
  | 0 => ⟨hv, le_rfl⟩
  | d + 1 => by
      obtain ⟨hmd, hcd⟩ := stage_mem_add K v hv d
      have hstep := stage_count_step_ge hmd
      rw [← Nat.add_assoc]
      refine ⟨?_, by omega⟩
      rw [stage]
      exact List.mem_append_left _ hmd

private lemma exists_crossing_below (m v : ℕ) (h0 : (stage 0).count v < m) :
    ∀ N : ℕ, m ≤ (stage N).count v →
      ∃ k : ℕ, (stage k).count v < m ∧ m ≤ (stage (k + 1)).count v
  | 0, hge => absurd hge (not_le.mpr h0)
  | N + 1, hge => by
      by_cases hN : m ≤ (stage N).count v
      · exact exists_crossing_below m v h0 N hN
      · exact ⟨N, by omega, hge⟩

theorem OMA.solution : OMA.R_oeis_a055180_R1_H2_R1.H1 := by
  intro m K v hm2 hv
  have h0 : (stage 0).count v < m := by
    have hle1 : (stage 0).count v ≤ 1 := by
      simpa [stage] using (List.count_le_length (a := v) (l := [4]))
    omega
  have hbig : m ≤ (stage (K + m)).count v := by
    have h := (stage_mem_add K v hv m).2
    omega
  exact exists_crossing_below m v h0 (K + m) hbig
