import OMAReductions.R_Erdos124_erdos124_ne_zero_R1

/-!
# Unconditional `3 ≤ D.card` Lower Bound and Cardinality Split (`|D| = 3` vs. `4 ≤ |D|`) for `Erdos124.erdos124.ne_zero.R1.H2`

Unconditionally proves that no 2-element base set `D = {a, b}` with `3 ≤ a, b` (`a ≠ b`) satisfies
the cleared-denominator sum condition `∏ d ∈ D, (d - 1) ≤ ∑ d ∈ D, ∏ e ∈ D.erase d, (e - 1)`:
for `D = {a, b}`, this reduces to `(a - 1) * (b - 1) ≤ (b - 1) + (a - 1)`, i.e.,
`(a - 2) * (b - 2) ≤ 1`, which is impossible for distinct integers `a, b ≥ 3`. Hence every valid
base set satisfies `3 ≤ D.card`.

Splits `Erdos124.erdos124.ne_zero.R1.H2` cleanly by the number of bases `D.card` into:
- `H1`: three-base systems (`D.card = 3`, e.g., `{3, 4, 7}`);
- `H2`: systems with at least four bases (`4 ≤ D.card`).
-/

namespace OMA.R_Erdos124_erdos124_ne_zero_R1_H2_R1

private lemma card_ge_three {D : Finset ℕ} (hcard2 : 2 ≤ D.card)
    (hge3 : ∀ d ∈ D, 3 ≤ d)
    (hsum : (∏ d ∈ D, (d - 1)) ≤ (∑ d ∈ D, ∏ e ∈ D.erase d, (e - 1))) :
    3 ≤ D.card := by
  by_contra hlt
  have h2 : D.card = 2 := by omega
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
  have ha : 3 ≤ a := hge3 a (by simp)
  have hb : 3 ≤ b := hge3 b (by simp)
  rw [Finset.prod_pair hab, Finset.sum_pair hab] at hsum
  have hea : ({a, b} : Finset ℕ).erase a = {b} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxa, rfl | rfl⟩
      · exact absurd rfl hxa
      · rfl
    · rintro rfl
      exact ⟨hab.symm, Or.inr rfl⟩
  have heb : ({a, b} : Finset ℕ).erase b = {a} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxb, rfl | rfl⟩
      · rfl
      · exact absurd rfl hxb
    · rintro rfl
      exact ⟨hab, Or.inl rfl⟩
  rw [hea, heb, Finset.prod_singleton, Finset.prod_singleton] at hsum
  have ha1 : 2 ≤ a - 1 := by omega
  have hb1 : 2 ≤ b - 1 := by omega
  have hne1 : a - 1 ≠ b - 1 := by omega
  rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
  · nlinarith
  · nlinarith

/-- Three-base systems (`D.card = 3`). -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ D : Finset ℕ, D.card = 3 → (∀ d ∈ D, 3 ≤ d) →
    (∏ d ∈ D, (d - 1)) ≤ (∑ d ∈ D, ∏ e ∈ D.erase d, (e - 1)) →
    D.gcd id = 1 →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ f : ℕ → Finset ℕ, ∑ d ∈ D, d ^ k * (∑ j ∈ f d, d ^ j) = n

/-- Multi-base systems with at least four bases (`4 ≤ D.card`). -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ D : Finset ℕ, 4 ≤ D.card → (∀ d ∈ D, 3 ≤ d) →
    (∏ d ∈ D, (d - 1)) ≤ (∑ d ∈ D, ∏ e ∈ D.erase d, (e - 1)) →
    D.gcd id = 1 →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ f : ℕ → Finset ℕ, ∑ d ∈ D, d ^ k * (∑ j ∈ f d, d ^ j) = n

theorem main : H1 → H2 → OMA.R_Erdos124_erdos124_ne_zero_R1.H2 := by
  intro h1 h2 k hk D hcard2 hge3 hsum hgcd
  have h3 : 3 ≤ D.card := card_ge_three hcard2 hge3 hsum
  by_cases hcard3 : D.card = 3
  · exact h1 k hk D hcard3 hge3 hsum hgcd
  · exact h2 k hk D (by omega) hge3 hsum hgcd

end OMA.R_Erdos124_erdos124_ne_zero_R1_H2_R1
