import OMAReductions.R_Erdos743_erdos_743_R1_H2_R2

/-!
The two triangular blocks construction of Zaks and Liu, as described in
M. Woźniak, Packing of graphs, Theorem 5.13. With zero-based labels the
larger block consists of edges with endpoint sum at least n - 1.
-/

namespace OMA.TriangularPacking

open SimpleGraph Erdos743

def zig {n : ℕ} (x : Fin n) : ℕ :=
  if x.val % 2 = 0 then x.val / 2 else n - 1 - x.val / 2

lemma zigStep {n : ℕ} (x y : Fin n) (h : x.val + 1 = y.val) :
    n ≤ zig x + zig y + 1 ∧ zig x + zig y ≤ n := by
  unfold zig
  split_ifs <;> omega

def Shape {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  (∃ c : Fin n, G = starGraph c) ∨ Nonempty (G ≃g pathGraph n)

/-- In the star case the remaining block starts one place later.
In the path case the two lowest diagonals are used up. -/
lemma outer {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (hg : Shape G) :
    ∃ (d : ℕ) (f : Fin n → ℕ), 1 ≤ d ∧ d ≤ 2 ∧ Function.Injective f ∧
      (∀ x, f x < n) ∧ ∀ x y, G.Adj x y →
        n ≤ f x + f y + 1 ∧
        ∀ a b : ℕ, a < n - 2 → b < n - 2 → n - 2 ≤ a + b + 1 →
          f x = a + d → f y = b + d → False := by
  rcases hg with ⟨c, rfl⟩ | he
  · let z : Fin n := ⟨n - 1, by omega⟩
    let f := fun x => (Equiv.swap c z x).val
    have hc : f c = n - 1 := by simp [f, z]
    refine ⟨1, f, by decide, by decide, fun _ _ h =>
      (Equiv.swap c z).injective (Fin.ext h), fun x => (Equiv.swap c z x).isLt, ?_⟩
    intro x y h
    rcases (starGraph_adj.mp h).2 with rfl | rfl <;> constructor
    all_goals first | omega | (intro a b ha hb hab hx hy; omega)
  · obtain ⟨e⟩ := he
    refine ⟨2, fun x => zig (e x), by decide, by decide, ?_, ?_, ?_⟩
    · intro x y h
      apply e.injective
      apply Fin.ext
      change zig (e x) = zig (e y) at h
      unfold zig at h
      split_ifs at h <;> omega
    · intro x
      change zig (e x) < n
      unfold zig
      split <;> omega
    · intro x y h
      have ha := pathGraph_adj.mp (e.map_rel_iff.mpr h)
      have hs : n ≤ zig (e x) + zig (e y) + 1 ∧ zig (e x) + zig (e y) ≤ n := by
        rcases ha with h' | h'
        · exact zigStep _ _ h'
        · rw [Nat.add_comm (zig (e x))]
          exact zigStep _ _ h'
      refine ⟨hs.1, ?_⟩
      intro a b ha hb hab hx hy
      dsimp only at hx hy
      omega

def Fits (n k : ℕ) : Prop := 2 ≤ k ∧ k ≤ n ∧ k % 2 = n % 2

structure Block (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) where
  f : (k : ℕ) → Fin k → ℕ
  inj : ∀ k, Fits n k → Function.Injective (f k)
  bound : ∀ k, Fits n k → ∀ x, f k x < n
  high : ∀ k, Fits n k → ∀ x y, (T k).Adj x y → n ≤ f k x + f k y + 1
  sep : ∀ k l, Fits n k → Fits n l → k < l →
    ∀ x y u v, (T k).Adj x y → (T l).Adj u v →
      f k x = f l u → f k y = f l v → False

lemma smaller {n k : ℕ} (hk : Fits n k) (hne : k ≠ n) : Fits (n - 2) k := by
  unfold Fits at *
  omega

lemma build (T : (k : ℕ) → SimpleGraph (Fin k)) (n : ℕ)
    (ht : ∀ k, 2 ≤ k → k ≤ n → Shape (T k)) : Nonempty (Block n T) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨B⟩ := ih (n - 2) (by omega) (fun k hk h => ht k hk (by omega))
      obtain ⟨d, g, hd, hd', gi, gb, gh⟩ := outer hn (T n) (ht n hn le_rfl)
      let f := Function.update (fun (k : ℕ) (x : Fin k) => B.f k x + d) n g
      have top : f n = g := Function.update_self _ _ _
      have low (k : ℕ) (h : k ≠ n) : f k = fun x => B.f k x + d :=
        Function.update_of_ne h _ _
      refine ⟨⟨f, ?_, ?_, ?_, ?_⟩⟩
      · intro k hk
        by_cases h : k = n
        · subst k
          rw [top]
          exact gi
        rw [low k h]
        exact fun _ _ he => B.inj k (smaller hk h) (Nat.add_right_cancel he)
      · intro k hk x
        by_cases h : k = n
        · subst k
          rw [top]
          exact gb x
        rw [low k h]
        have := B.bound k (smaller hk h) x
        dsimp only
        omega
      · intro k hk x y ha
        by_cases h : k = n
        · subst k
          rw [top]
          exact (gh x y ha).1
        rw [low k h]
        have := B.high k (smaller hk h) x y ha
        dsimp only
        omega
      · intro k l hk hl hkl x y u v ha hb
        have h : k ≠ n := by have := hl.2.1; omega
        rw [low k h]
        have sk := smaller hk h
        by_cases h' : l = n
        · subst l
          rw [top]
          intro hx hy
          exact (gh u v hb).2 _ _ (B.bound k sk x) (B.bound k sk y)
            (B.high k sk x y ha) hx.symm hy.symm
        rw [low l h']
        exact fun hx hy => B.sep k l sk (smaller hl h') hkl x y u v ha hb
          (Nat.add_right_cancel hx) (Nat.add_right_cancel hy)
    · have bad (k : ℕ) (h : Fits n k) : False := hn (h.1.trans h.2.1)
      exact ⟨⟨fun _ _ => 0, fun k h => (bad k h).elim, fun k h => (bad k h).elim,
        fun k h => (bad k h).elim, fun k _ h => (bad k h).elim⟩⟩

end OMA.TriangularPacking

open SimpleGraph Erdos743 OMA.TriangularPacking

theorem OMA.solution : OMA.R_Erdos743_erdos_743_R1_H2_R2.H1 := by
  intro n T ht _
  obtain ⟨A⟩ := build T n (fun k hk hl => (ht k ⟨hk, hl⟩).2)
  obtain ⟨B⟩ := build T (n - 1) (fun k hk hl => (ht k ⟨hk, by omega⟩).2)
  have other (k : Set.Icc 2 n) (h : ¬ Fits n k) : Fits (n - 1) k := by
    have := k.2.1
    have := k.2.2
    unfold Fits at *
    omega
  classical
  let f (k : Set.Icc 2 n) (x : Fin k) : Fin n :=
    if h : Fits n k then ⟨A.f k x, A.bound k h x⟩
    else ⟨n - 2 - B.f k x, by have := (other k h).1; have := k.2.2; omega⟩
  have lo (k : Set.Icc 2 n) (h : ¬ Fits n k) (x y : Fin k) (ha : (T k).Adj x y) :
      n - 2 - B.f k x + (n - 2 - B.f k y) + 1 < n := by
    have hk := other k h
    have hx := B.bound k hk x
    have hy := B.bound k hk y
    have := B.high k hk x y ha
    omega
  refine ⟨f, ?_, ?_⟩
  · intro k x y he
    have hv := congrArg Fin.val he
    by_cases h : Fits n k
    · simp only [f, dif_pos h] at hv
      exact A.inj k h hv
    simp only [f, dif_neg h] at hv
    have hk := other k h
    have hx := B.bound k hk x
    have hy := B.bound k hk y
    apply B.inj k hk
    omega
  · intro k l hkl
    apply Set.disjoint_left.mpr
    intro e he hf
    induction e using Sym2.ind with
    | _ a b =>
    rw [mem_edgeSet, map_adj'] at he hf
    obtain ⟨-, x, y, ha, rfl, rfl⟩ := he
    obtain ⟨-, u, v, hb, hu, hv⟩ := hf
    have hx := congrArg Fin.val hu
    have hy := congrArg Fin.val hv
    by_cases hk : Fits n k <;> by_cases hl : Fits n l <;>
      simp only [f, hk, hl, ↓reduceDIte] at hx hy
    · exact A.sep k l hk hl hkl x y u v ha hb hx.symm hy.symm
    · have := A.high k hk x y ha
      have := lo l hl u v hb
      omega
    · have := A.high l hl u v hb
      have := lo k hk x y ha
      omega
    · have sk := other k hk
      have sl := other l hl
      have bx := B.bound k sk x
      have by' := B.bound k sk y
      have bu := B.bound l sl u
      have bv := B.bound l sl v
      exact B.sep k l sk sl hkl x y u v ha hb (by omega) (by omega)
