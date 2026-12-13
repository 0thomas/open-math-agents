import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R3

open Filter Real Set
open scoped Topology


/-- A sieve input. In a dyadic interval there are runs of primes covered by
shrinking windows around the shifts, with two different windows occupied.
No bound on the number of primes per window is required. -/
def H1 : Prop := ∃ m : ℕ, ∀ β : Fin (m+1) → ℝ, (∀ i, 0 ≤ β i) → StrictMono β →
  ∃ (x ε : ℕ → ℝ) (a b : ℕ → ℕ) (c : ℕ → ℕ → Fin (m+1)),
    Tendsto x atTop atTop ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ k, k ≤ a k ∧ a k ≤ b k ∧ c k (a k) < c k (b k) ∧
      ∀ n ∈ Icc (a k) (b k), x k ≤ (Nat.nth Nat.Prime n : ℝ) ∧ (Nat.nth Nat.Prime n : ℝ) ≤ 2 * x k ∧
        |((Nat.nth Nat.Prime n : ℝ) - x k) / log (x k) - β (c k n)| ≤ ε k

/-- Logarithms are asymptotically constant in relative terms on dyadic intervals. -/
def H2 : Prop := ∀ x y : ℕ → ℝ, Tendsto x atTop atTop →
  (∀ k, x k ≤ y k ∧ y k ≤ 2 * x k) →
  Tendsto (fun k => log (x k) / log (y k)) atTop (𝓝 1)

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1.H1 := by
  rintro ⟨m, runs⟩ scale
  refine ⟨m, ?_⟩
  intro β hβ mono
  let p (n : ℕ) : ℝ := Nat.nth Nat.Prime n
  obtain ⟨x, ε, a, b, c, hx, he, hr⟩ := runs β hβ mono
  have step (k : ℕ) : ∃ n, a k ≤ n ∧ n + 1 ≤ b k ∧ c k n < c k (n+1) := by
    obtain ⟨_, hab, hlt, _⟩ := hr k
    by_contra! h
    have aux (t : ℕ) (ha : a k ≤ t) (hb : t ≤ b k) : c k t ≤ c k (a k) := by
      induction t, ha using Nat.le_induction with
      | base => exact le_rfl
      | succ t ht ih => exact (h t ht hb).trans (ih (by omega))
    exact hlt.not_ge (aux _ hab le_rfl)
  choose n ha hb hc using step
  have left (k : ℕ) := (hr k).2.2.2 (n k) ⟨ha k, Nat.le_of_succ_le (hb k)⟩
  have right (k : ℕ) := (hr k).2.2.2 (n k+1) ⟨Nat.le_succ_of_le (ha k), hb k⟩
  have hs := scale x (fun k => p (n k)) hx (fun k => ⟨(left k).1, (left k).2.1⟩)
  have hn : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k => (hr k).1.trans (ha k)) tendsto_id
  obtain ⟨u, hu, hnu⟩ := strictMono_subseq_of_tendsto_atTop hn
  let pair (k : ℕ) := (c k (n k), c k (n k+1))
  obtain ⟨ij, _, hf⟩ := (frequently_exists_finite
    (finite_univ : (univ : Set (Fin (m+1) × Fin (m+1))).Finite)
    (l := (atTop : Filter ℕ)) (p := fun z t => pair (u t) = z)).mp
      (Frequently.of_forall fun t => ⟨_, mem_univ _, rfl⟩)
  obtain ⟨v, hv, eq⟩ := extraction_of_frequently_atTop hf
  let w := u ∘ v
  have hw : Tendsto w atTop atTop := (hu.comp hv).tendsto_atTop
  refine ⟨ij.1, ij.2, ?_, n ∘ w, hnu.comp hv, ?_⟩
  · rw [← eq 0]
    exact hc _
  have close (f : ℕ → ℝ) (z : ℝ) (h : ∀ t, |f t - z| ≤ ε (w t)) :
      Tendsto f atTop (𝓝 z) := by
    rw [Metric.tendsto_nhds]
    intro δ hd
    filter_upwards [(he.comp hw).eventually (gt_mem_nhds hd)] with t ht
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (h t) ht
  have hl := close (fun t => (p (n (w t)) - x (w t)) / log (x (w t))) (β ij.1)
    (fun t => by rw [← eq t]; exact (left (w t)).2.2)
  have hr' := close (fun t => (p (n (w t)+1) - x (w t)) / log (x (w t))) (β ij.2)
    (fun t => by rw [← eq t]; exact (right (w t)).2.2)
  have lim := (hr'.sub hl).mul (hs.comp hw)
  rw [mul_one] at lim
  apply lim.congr'
  filter_upwards [(hx.comp hw).eventually (eventually_gt_atTop 1)] with t ht
  have nz : log (x (w t)) ≠ 0 := (log_pos (show 1 < x (w t) from ht)).ne'
  simp only [Function.comp_apply, w, ← sub_div, sub_sub_sub_cancel_right,
    div_mul_div_cancel₀ (show log (x (u (v t))) ≠ 0 from nz), primeGap, p, Nat.cast_sub
      (Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_succ _))]

end OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R3
