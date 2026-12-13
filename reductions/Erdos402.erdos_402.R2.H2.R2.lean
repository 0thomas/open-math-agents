import OMAReductions.R_Erdos402_erdos_402_R2

namespace OMA.R_Erdos402_erdos_402_R2_H2_R2

/- In each colour class, mark every element except its maximum.
There are at least n-p+1 marks but only n-p-1 possible positive labels.
The relation L allows a mark to have several possible labels. -/
def H1 : Prop := ∀ (A : Finset ℕ) (n p : ℕ) (c : ℕ → ℕ) (L : ℕ → ℕ → Prop),
  A.card = n → p < n →
  (∀ a ∈ A, 0 < c a ∧ c a < p) →
  (∀ a ∈ A, ∀ b ∈ A, a < b → c a = c b →
    ∃ u : ℕ, 0 < u ∧ u + p < n ∧ L a u) →
  ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧
    ∃ u : ℕ, 0 < u ∧ u + p < n ∧ L a u ∧ L b u

/- A packing problem for integers whose pairwise ratios admit numerators
and denominators below n. For every prime in the upper half interval the
family contains two distinct dilates of the same two-point pattern. -/
def H2 : Prop := ∀ (n : ℕ) (A : Finset ℕ), 7001 ≤ n → ¬ n.Prime →
  0 ∉ A → A.gcd id = 1 → (¬ ∀ a ∈ A, Squarefree a) →
  (∀ a ∈ A, a ∣ (Finset.Ico 1 n).lcm id) →
  (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2*p < n) →
  (∀ a ∈ A, ∀ b ∈ A, ∃ x y : ℕ, 0 < x ∧ x < n ∧ 0 < y ∧ y < n ∧ a*y = b*x) →
  (∀ p : ℕ, p.Prime → n ≤ 2*p → p < n →
    ∃ u d e : ℕ, 0 < u ∧ u+p < n ∧ d ≠ e ∧
      d*u ∈ A ∧ d*(u+p) ∈ A ∧ e*u ∈ A ∧ e*(u+p) ∈ A) →
  A.card < n

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R2.H2 := by
  intro count pack A h0 hg hn hc hs hl hp
  by_contra bad
  have splitPair (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) :
      ∃ d x y : ℕ, 0 < d ∧ 0 < x ∧ x < A.card ∧ 0 < y ∧ y < A.card ∧
        a = d*x ∧ b = d*y := by
    have pa := OMA.R_Erdos402_erdos_402_R2.Glue.pos_of_mem h0 ha
    have pb := OMA.R_Erdos402_erdos_402_R2.Glue.pos_of_mem h0 hb
    have pd := Nat.gcd_pos_of_pos_left b pa
    obtain ⟨x,hx⟩ := Nat.gcd_dvd_left a b
    obtain ⟨y,hy⟩ := Nat.gcd_dvd_right a b
    refine ⟨_,x,y,pd,?_,?_,?_,?_,hx,hy⟩
    · by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hx
      omega
    · by_contra! h
      exact bad ⟨a,ha,b,hb, by simpa only [mul_comm A.card, ← hx] using
        (Nat.mul_le_mul_left (a.gcd b) h : a.gcd b * A.card ≤ a.gcd b * x)⟩
    · by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hy
      omega
    · by_contra! h
      apply bad
      refine ⟨b,hb,a,ha,?_⟩
      rw [Nat.gcd_comm, mul_comm]
      apply le_trans _ hy.ge
      exact Nat.mul_le_mul_left _ h
  apply (lt_irrefl A.card)
  apply pack A.card A hn hc h0 hg hs hl hp
  · intro a ha b hb
    obtain ⟨d,x,y,_,px,lx,py,ly,ax,by'⟩ := splitPair a ha b hb
    exact ⟨x,y,px,lx,py,ly,by rw [ax,by']; ring⟩
  intro p prime half lt
  have free (a : ℕ) (ha : a ∈ A) : ¬ p ∣ a := fun h => (hp a ha p prime h).not_ge half
  let L (a u : ℕ) := ∃ d : ℕ, a = d*u ∧ d*(u+p) ∈ A
  have colors (a : ℕ) (ha : a ∈ A) : 0 < a % p ∧ a % p < p :=
    ⟨Nat.pos_of_ne_zero (fun h => free a ha (Nat.dvd_of_mod_eq_zero h)), Nat.mod_lt _ prime.pos⟩
  have label (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A)
      (ab : a < b) (eq : a % p = b % p) :
      ∃ u : ℕ, 0 < u ∧ u+p < A.card ∧ L a u := by
    obtain ⟨d,x,y,pd,px,_,_,ly,ax,by'⟩ := splitPair a ha b hb
    have xy : x < y := by
      rw [ax,by'] at ab
      exact Nat.lt_of_mul_lt_mul_left ab
    have dvd : p ∣ b-a := (Nat.modEq_iff_dvd' ab.le).mp eq
    rw [ax,by',← Nat.mul_sub] at dvd
    have gap := (prime.dvd_mul.mp dvd).resolve_left
      (fun h => free a ha (ax.symm ▸ dvd_mul_of_dvd_left h x : p ∣ a))
    obtain ⟨k,hk⟩ := gap
    have step : y = x+p := by
      rcases k with _|_|k
      · simp at hk; omega
      · simp at hk; omega
      · have bound : p * 2 ≤ y - x := hk.symm ▸ (Nat.mul_le_mul_left p (show 2 ≤ k + 1 + 1 by omega))
        omega
    exact ⟨x,px,by omega,d,ax,by rw [← step,← by']; exact hb⟩
  obtain ⟨a,ha,b,hb,ne,u,pu,lu,⟨d,ad,hd⟩,⟨e,be,he⟩⟩ :=
    count A A.card p (fun a => a % p) L rfl lt colors label
  exact ⟨u,d,e,pu,lu,by intro h; rw [ad,be,h] at ne; contradiction,
    ad ▸ ha,hd,be ▸ hb,he⟩

end OMA.R_Erdos402_erdos_402_R2_H2_R2
