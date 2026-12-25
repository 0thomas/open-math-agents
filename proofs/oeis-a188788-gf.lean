import OMAStatements.S_oeis_a188788_gf

namespace OMA.S_oeis_a188788_gf.Sol2

abbrev V := ℤ × ℤ × ℤ × ℤ
abbrev S := Fin 8 × Fin 8 × Fin 8 × Fin 8
abbrev P (n : ℕ) := Fin n × Fin n × Fin n × Fin n

def dir : Fin 8 → V := ![(1,0,0,0), (-1,0,0,0), (0,1,0,0), (0,-1,0,0), (0,0,1,0), (0,0,-1,0),
  (0,0,0,1), (0,0,0,-1)]

def pos (s : S) : Fin 5 → V :=
  ![0, dir s.1, dir s.1 + dir s.2.1, dir s.1 + dir s.2.1 + dir s.2.2.1,
    dir s.1 + dir s.2.1 + dir s.2.2.1 + dir s.2.2.2]

def valid (s : S) : Prop := ∀ i j : Fin 5, pos s i = pos s j → i = j

instance (s : S) : Decidable (valid s) := by unfold valid; infer_instance

def lo (c : Fin 5 → ℤ) : ℤ := min (c 0) (min (c 1) (min (c 2) (min (c 3) (c 4))))
def hi (c : Fin 5 → ℤ) : ℤ := max (c 0) (max (c 1) (max (c 2) (max (c 3) (c 4))))
def span (c : Fin 5 → ℤ) : ℕ := (hi c - lo c).toNat

def g (n : ℕ) (s : S) : ℕ :=
  if valid s then (n - span (fun k => (pos s k).1)) * (n - span (fun k => (pos s k).2.1)) *
    (n - span (fun k => (pos s k).2.2.1)) * (n - span (fun k => (pos s k).2.2.2)) else 0

def toZ {n : ℕ} (p : P n) : V := ((p.1 : ℤ), (p.2.1 : ℤ), (p.2.2.1 : ℤ), (p.2.2.2 : ℤ))

def inBox (n : ℕ) (v : V) : Prop :=
  0 ≤ v.1 ∧ v.1 < n ∧ 0 ≤ v.2.1 ∧ v.2.1 < n ∧ 0 ≤ v.2.2.1 ∧ v.2.2.1 < n ∧
    0 ≤ v.2.2.2 ∧ v.2.2.2 < n

def fits (n : ℕ) (s : S) (p : P n) : Prop := ∀ k, inBox n (toZ p + pos s k)

def ofZ {n : ℕ} (v : V) (h : inBox n v) : P n :=
  (⟨v.1.toNat, by unfold inBox at h; omega⟩, ⟨v.2.1.toNat, by unfold inBox at h; omega⟩,
    ⟨v.2.2.1.toNat, by unfold inBox at h; omega⟩, ⟨v.2.2.2.toNat, by unfold inBox at h; omega⟩)

theorem toZ_ofZ {n : ℕ} (v : V) (h : inBox n v) : toZ (ofZ v h) = v := by
  obtain ⟨a, b, c, d⟩ := v
  simp only [inBox] at h
  simp only [toZ, ofZ, Prod.mk.injEq]
  omega

theorem toZ_inj {n : ℕ} {p q : P n} (h : toZ p = toZ q) : p = q := by
  obtain ⟨a, b, c, d⟩ := p
  obtain ⟨a', b', c', d'⟩ := q
  simp only [toZ, Prod.mk.injEq] at h
  simp only [Prod.mk.injEq, Fin.ext_iff]
  omega

theorem inBox_toZ {n : ℕ} (p : P n) : inBox n (toZ p) := by
  obtain ⟨a, b, c, d⟩ := p
  simp only [inBox, toZ]
  omega

theorem l1 (x y z t : ℤ) (h : x.natAbs + y.natAbs + z.natAbs + t.natAbs = 1) :
    ∃ j, (-x, -y, -z, -t) = dir j := by
  have hx : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  have hy : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  have hz : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  have ht : t = -1 ∨ t = 0 ∨ t = 1 := by omega
  revert h
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> decide

theorem adj_iff {n : ℕ} (p q : P n) : Adj p q ↔ ∃ j, toZ q = toZ p + dir j := by
  obtain ⟨a, b, c, d⟩ := p
  obtain ⟨a', b', c', d'⟩ := q
  unfold Adj
  simp only [toZ]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := l1 _ _ _ _ h
    refine ⟨j, ?_⟩
    rw [← hj]
    simp only [Prod.mk_add_mk, Prod.mk.injEq]
    omega
  · rintro ⟨j, h⟩
    fin_cases j <;> simp [dir, Prod.ext_iff] at h <;> omega

theorem dir_inj : Function.Injective dir := by decide

noncomputable def stepOf (d : V) : Fin 8 := by
  classical
  exact if h : ∃ j, d = dir j then h.choose else 0

theorem stepOf_spec {d : V} (h : ∃ j, d = dir j) : d = dir (stepOf d) := by
  unfold stepOf
  simp only [dif_pos h]
  exact h.choose_spec

theorem stepOf_dir (j : Fin 8) : stepOf (dir j) = j :=
  dir_inj (stepOf_spec ⟨j, rfl⟩).symm

theorem step_adj {n : ℕ} {p q : P n} (h : Adj p q) :
    toZ q = toZ p + dir (stepOf (toZ q - toZ p)) := by
  obtain ⟨j, hj⟩ := (adj_iff p q).1 h
  rw [← stepOf_spec ⟨j, by rw [hj]; abel⟩]
  abel

noncomputable def st {n : ℕ} (w : Fin 5 → P n) : S :=
  (stepOf (toZ (w 1) - toZ (w 0)), stepOf (toZ (w 2) - toZ (w 1)),
    stepOf (toZ (w 3) - toZ (w 2)), stepOf (toZ (w 4) - toZ (w 3)))

theorem key {n : ℕ} (w : Fin 5 → P n) (hw : IsWalk w) (k : Fin 5) :
    toZ (w k) = toZ (w 0) + pos (st w) k := by
  obtain ⟨-, h1, h2, h3, h4⟩ := hw
  have e1 := step_adj h1
  have e2 := step_adj h2
  have e3 := step_adj h3
  have e4 := step_adj h4
  unfold st
  generalize stepOf (toZ (w 1) - toZ (w 0)) = a1 at e1 ⊢
  generalize stepOf (toZ (w 2) - toZ (w 1)) = a2 at e2 ⊢
  generalize stepOf (toZ (w 3) - toZ (w 2)) = a3 at e3 ⊢
  generalize stepOf (toZ (w 4) - toZ (w 3)) = a4 at e4 ⊢
  fin_cases k <;> simp only [pos, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
  · rw [e1]
  · rw [e2, e1]; abel
  · rw [e3, e2, e1]; abel
  · rw [e4, e3, e2, e1]; abel

theorem pos_zero (s : S) : pos s 0 = 0 := rfl

theorem fitsW {n : ℕ} (w : Fin 5 → P n) (hw : IsWalk w) : fits n (st w) (w 0) := by
  intro k
  rw [← key w hw k]
  exact inBox_toZ _

theorem validW {n : ℕ} (w : Fin 5 → P n) (hw : IsWalk w) : valid (st w) := by
  intro i j h
  apply hw.1
  apply toZ_inj
  rw [key w hw i, key w hw j, h]

theorem walkOf {n : ℕ} (s : S) (p : P n) (hv : valid s) (hf : fits n s p) :
    IsWalk (fun k => ofZ (toZ p + pos s k) (hf k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    have := congrArg toZ h
    simp only [toZ_ofZ] at this
    exact hv i j (add_left_cancel this)
  all_goals
    rw [adj_iff]
    simp only [toZ_ofZ]
  · exact ⟨s.1, by simp [pos]⟩
  · exact ⟨s.2.1, by simp [pos]; abel⟩
  · exact ⟨s.2.2.1, by simp [pos]; abel⟩
  · exact ⟨s.2.2.2, by simp [pos]; abel⟩

noncomputable def E (n : ℕ) :
    {w : Fin 5 → P n // IsWalk w} ≃ {x : S × P n // valid x.1 ∧ fits n x.1 x.2} where
  toFun w := ⟨(st w.1, w.1 0), validW w.1 w.2, fitsW w.1 w.2⟩
  invFun x := ⟨fun k => ofZ (toZ x.1.2 + pos x.1.1 k) (x.2.2 k), walkOf _ _ x.2.1 x.2.2⟩
  left_inv w := by
    apply Subtype.ext
    funext k
    apply toZ_inj
    rw [toZ_ofZ]
    exact (key w.1 w.2 k).symm
  right_inv x := by
    obtain ⟨⟨⟨a, b, c, d⟩, p⟩, hv, hf⟩ := x
    apply Subtype.ext
    simp only [st, toZ_ofZ]
    refine Prod.ext ?_ ?_
    · simp only [pos]
      simp [stepOf_dir]
    · apply toZ_inj
      simp [toZ_ofZ, pos_zero]

def F (n : ℕ) (c : Fin 5 → ℤ) (x : Fin n) : Prop := ∀ k, 0 ≤ (x : ℤ) + c k ∧ (x : ℤ) + c k < n

theorem cnt1 (n : ℕ) (c : Fin 5 → ℤ) (h0 : c 0 = 0)
    [inst : Fintype {x : Fin n // F n c x}] :
    Fintype.card {x : Fin n // F n c x} = n - span c := by
  classical
  unfold F at inst ⊢
  rw [show inst = Subtype.fintype _ from Subsingleton.elim _ _]
  rw [Fintype.card_subtype, ← Finset.card_map Fin.valEmbedding]
  have e : (Finset.univ.filter (fun x : Fin n => ∀ k, 0 ≤ (x : ℤ) + c k ∧ (x : ℤ) + c k < n)).map
      Fin.valEmbedding = Finset.Ico (-lo c).toNat (n - (hi c).toNat) := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    have hl : lo c ≤ 0 := by unfold lo; omega
    have hh : 0 ≤ hi c := by unfold hi; omega
    constructor
    · rintro ⟨x, hx, rfl⟩
      have := hx 0; have := hx 1; have := hx 2; have := hx 3; have := hx 4
      unfold lo hi at *
      omega
    · intro hm
      refine ⟨⟨m, by omega⟩, fun k => ?_, rfl⟩
      unfold lo hi at *
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  rw [e, Nat.card_Ico]
  unfold span
  have hl : lo c ≤ 0 := by unfold lo; omega
  have hh : 0 ≤ hi c := by unfold hi; omega
  omega


theorem fits_iff {n : ℕ} (s : S) (p : P n) : fits n s p ↔
    F n (fun k => (pos s k).1) p.1 ∧ F n (fun k => (pos s k).2.1) p.2.1 ∧
      F n (fun k => (pos s k).2.2.1) p.2.2.1 ∧ F n (fun k => (pos s k).2.2.2) p.2.2.2 := by
  simp only [fits, inBox, toZ, F, Prod.fst_add, Prod.snd_add]
  constructor
  · intro h
    exact ⟨fun k => ⟨(h k).1, (h k).2.1⟩, fun k => ⟨(h k).2.2.1, (h k).2.2.2.1⟩,
      fun k => ⟨(h k).2.2.2.2.1, (h k).2.2.2.2.2.1⟩, fun k => ⟨(h k).2.2.2.2.2.2.1, (h k).2.2.2.2.2.2.2⟩⟩
  · rintro ⟨h1, h2, h3, h4⟩ k
    exact ⟨(h1 k).1, (h1 k).2, (h2 k).1, (h2 k).2, (h3 k).1, (h3 k).2, (h4 k).1, (h4 k).2⟩

def EF (n : ℕ) (s : S) : {p : P n // fits n s p} ≃
    {x // F n (fun k => (pos s k).1) x} × {x // F n (fun k => (pos s k).2.1) x} ×
      {x // F n (fun k => (pos s k).2.2.1) x} × {x // F n (fun k => (pos s k).2.2.2) x} where
  toFun p := (⟨p.1.1, ((fits_iff s p.1).1 p.2).1⟩, ⟨p.1.2.1, ((fits_iff s p.1).1 p.2).2.1⟩,
    ⟨p.1.2.2.1, ((fits_iff s p.1).1 p.2).2.2.1⟩, ⟨p.1.2.2.2, ((fits_iff s p.1).1 p.2).2.2.2⟩)
  invFun x := ⟨(x.1.1, x.2.1.1, x.2.2.1.1, x.2.2.2.1),
    (fits_iff s _).2 ⟨x.1.2, x.2.1.2, x.2.2.1.2, x.2.2.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_fits (n : ℕ) (s : S) [Fintype {p : P n // fits n s p}] :
    Fintype.card {p : P n // fits n s p} =
      (n - span (fun k => (pos s k).1)) * (n - span (fun k => (pos s k).2.1)) *
        (n - span (fun k => (pos s k).2.2.1)) * (n - span (fun k => (pos s k).2.2.2)) := by
  classical
  rw [Fintype.card_congr (EF n s)]
  simp only [Fintype.card_prod]
  rw [cnt1 n _ (pos_zero s ▸ rfl), cnt1 n _ (pos_zero s ▸ rfl), cnt1 n _ (pos_zero s ▸ rfl),
    cnt1 n _ (pos_zero s ▸ rfl)]
  ring

theorem a_eq (n : ℕ) : a n = ∑ s : S, g n s := by
  classical
  unfold a
  rw [Fintype.card_congr (E n), Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold g
  by_cases hv : valid s
  · simp only [hv, true_and, if_true]
    rw [← card_fits n s, Fintype.card_subtype, Finset.card_filter]
  · simp [hv]

def pl (s : S) : List V :=
  [0, dir s.1, dir s.1 + dir s.2.1, dir s.1 + dir s.2.1 + dir s.2.2.1,
    dir s.1 + dir s.2.1 + dir s.2.2.1 + dir s.2.2.2]

def sp5 : List ℤ → ℕ
  | [a, b, c, d, e] => (max a (max b (max c (max d e))) - min a (min b (min c (min d e)))).toNat
  | _ => 0

def gf (n : ℕ) (s : S) : ℕ :=
  if (pl s).Nodup then (n - sp5 ((pl s).map (·.1))) * (n - sp5 ((pl s).map (·.2.1))) *
    (n - sp5 ((pl s).map (·.2.2.1))) * (n - sp5 ((pl s).map (·.2.2.2))) else 0

theorem pl_eq (s : S) : pl s = List.ofFn (pos s) := by
  simp [pl, pos, List.ofFn_succ]

theorem valid_iff (s : S) : valid s ↔ (pl s).Nodup := by
  rw [pl_eq, List.nodup_ofFn]; rfl

theorem g_eq (n : ℕ) (s : S) : g n s = gf n s := by
  unfold g gf
  simp only [valid_iff]
  rfl

def gl (n : ℕ) : ℕ := ((List.finRange 8).map fun a => ((List.finRange 8).map fun b =>
  ((List.finRange 8).map fun c => ((List.finRange 8).map fun d => gf n (a, b, c, d)).sum).sum).sum).sum

theorem sum_eq (n : ℕ) : ∑ s : S, g n s = gl n := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_def, g_eq, gl]

set_option maxRecDepth 100000 in
theorem v1 : ∑ s : S, g 1 s = 0 := by
  rw [sum_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem v2 : ∑ s : S, g 2 s = 1536 := by
  rw [sum_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem v3 : ∑ s : S, g 3 s = 39408 := by
  rw [sum_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem v4 : ∑ s : S, g 4 s = 217728 := by
  rw [sum_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem v5 : ∑ s : S, g 5 s = 702904 := by
  rw [sum_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem v6 : ∑ s : S, g 6 s = 1726080 := by
  rw [sum_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem v7 : ∑ s : S, g 7 s = 3583320 := by
  rw [sum_eq]; decide +kernel

set_option maxRecDepth 100000 in
theorem v8 : ∑ s : S, g 8 s = 6635392 := by
  rw [sum_eq]; decide +kernel

theorem dbound (j : Fin 8) : -1 ≤ (dir j).1 ∧ (dir j).1 ≤ 1 ∧ -1 ≤ (dir j).2.1 ∧ (dir j).2.1 ≤ 1 ∧
    -1 ≤ (dir j).2.2.1 ∧ (dir j).2.2.1 ≤ 1 ∧ -1 ≤ (dir j).2.2.2 ∧ (dir j).2.2.2 ≤ 1 := by
  revert j; decide

theorem spans : ∀ s : S, span (fun k => (pos s k).1) ≤ 4 ∧ span (fun k => (pos s k).2.1) ≤ 4 ∧
    span (fun k => (pos s k).2.2.1) ≤ 4 ∧ span (fun k => (pos s k).2.2.2) ≤ 4 := by
  rintro ⟨a, b, c, d⟩
  have ha := dbound a
  have hb := dbound b
  have hc := dbound c
  have hd := dbound d
  simp only [span, hi, lo, pos, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
  omega

theorem g_rec (s : S) (m : ℕ) : (g (m + 9) s : ℤ) = 5 * g (m + 8) s - 10 * g (m + 7) s +
    10 * g (m + 6) s - 5 * g (m + 5) s + g (m + 4) s := by
  unfold g
  split_ifs
  · obtain ⟨h1, h2, h3, h4⟩ := spans s
    generalize span (fun k => (pos s k).1) = d1 at *
    generalize span (fun k => (pos s k).2.1) = d2 at *
    generalize span (fun k => (pos s k).2.2.1) = d3 at *
    generalize span (fun k => (pos s k).2.2.2) = d4 at *
    push_cast [show d1 ≤ m + 4 by omega, show d2 ≤ m + 4 by omega, show d3 ≤ m + 4 by omega,
      show d4 ≤ m + 4 by omega, show d1 ≤ m + 5 by omega, show d2 ≤ m + 5 by omega,
      show d3 ≤ m + 5 by omega, show d4 ≤ m + 5 by omega, show d1 ≤ m + 6 by omega,
      show d2 ≤ m + 6 by omega, show d3 ≤ m + 6 by omega, show d4 ≤ m + 6 by omega,
      show d1 ≤ m + 7 by omega, show d2 ≤ m + 7 by omega, show d3 ≤ m + 7 by omega,
      show d4 ≤ m + 7 by omega, show d1 ≤ m + 8 by omega, show d2 ≤ m + 8 by omega,
      show d3 ≤ m + 8 by omega, show d4 ≤ m + 8 by omega, show d1 ≤ m + 9 by omega,
      show d2 ≤ m + 9 by omega, show d3 ≤ m + 9 by omega, show d4 ≤ m + 9 by omega]
    ring
  · simp

theorem a_rec (m : ℕ) : (a (m + 9) : ℤ) = 5 * a (m + 8) - 10 * a (m + 7) +
    10 * a (m + 6) - 5 * a (m + 5) + a (m + 4) := by
  simp only [a_eq]
  push_cast
  rw [Finset.sum_congr rfl (fun s _ => g_rec s m)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem recurrence (n : ℕ) (hn : 9 ≤ n) :
    (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  rw [a_rec m]
  simp only [show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega,
    show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega,
    show m + 9 - 5 = m + 4 by omega]

open PowerSeries in
theorem coeff_mul_CX (A : ℚ⟦X⟧) (c : ℚ) (j k : ℕ) :
    coeff k (A * (C c * X ^ j)) = if j ≤ k then c * coeff (k - j) A else 0 := by
  rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow', mul_ite, mul_zero]

theorem a_recQ (m : ℕ) : (a (m + 9) : ℚ) = 5 * a (m + 8) - 10 * a (m + 7) +
    10 * a (m + 6) - 5 * a (m + 5) + a (m + 4) := by
  exact_mod_cast a_rec m

open PowerSeries in
theorem gen_fun :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 5 =
        8 * X ^ 2 * (192 + 3966 * X + 4506 * X ^ 2 - 877 * X ^ 3 + 305 * X ^ 4 + 23 * X ^ 5 -
          27 * X ^ 6) := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have hpow : A * ((1 : ℚ⟦X⟧) - X) ^ 5 =
      A * (C (1 : ℚ) * X ^ 0) - A * (C (5 : ℚ) * X ^ 1) + A * (C (10 : ℚ) * X ^ 2) -
        A * (C (10 : ℚ) * X ^ 3) + A * (C (5 : ℚ) * X ^ 4) - A * (C (1 : ℚ) * X ^ 5) := by
    simp only [map_one, map_ofNat]
    ring
  have hrhs : (8 : ℚ⟦X⟧) * X ^ 2 * (192 + 3966 * X + 4506 * X ^ 2 - 877 * X ^ 3 + 305 * X ^ 4 +
      23 * X ^ 5 - 27 * X ^ 6) =
      C (1536 : ℚ) * X ^ 2 + C (31728 : ℚ) * X ^ 3 + C (36048 : ℚ) * X ^ 4 -
        C (7016 : ℚ) * X ^ 5 + C (2440 : ℚ) * X ^ 6 + C (184 : ℚ) * X ^ 7 -
        C (216 : ℚ) * X ^ 8 := by
    simp only [map_ofNat]
    ring
  rw [hpow, hrhs]
  ext k
  simp only [map_sub, map_add, coeff_C_mul_X_pow, coeff_mul_CX, hA, coeff_mk, zero_le, if_true,
    Nat.sub_zero, one_mul]
  have h1 : (a 1 : ℚ) = 0 := by rw [a_eq, v1]; simp
  have h2 : (a 2 : ℚ) = 1536 := by rw [a_eq, v2]; simp
  have h3 : (a 3 : ℚ) = 39408 := by rw [a_eq, v3]; simp
  have h4 : (a 4 : ℚ) = 217728 := by rw [a_eq, v4]; simp
  have h5 : (a 5 : ℚ) = 702904 := by rw [a_eq, v5]; simp
  have h6 : (a 6 : ℚ) = 1726080 := by rw [a_eq, v6]; simp
  have h7 : (a 7 : ℚ) = 3583320 := by rw [a_eq, v7]; simp
  have h8 : (a 8 : ℚ) = 6635392 := by rw [a_eq, v8]; simp
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  all_goals try (simp only [Nat.reduceAdd, Nat.reduceSub, h1, h2, h3, h4, h5, h6, h7, h8]; norm_num; done)
  simp only [show ¬ (j + 9 = 0) by omega, show 1 ≤ j + 9 by omega, show 2 ≤ j + 9 by omega,
    show 3 ≤ j + 9 by omega, show 4 ≤ j + 9 by omega, show 5 ≤ j + 9 by omega,
    show j + 9 - 1 = j + 8 by omega,
    show j + 9 - 2 = j + 7 by omega, show j + 9 - 3 = j + 6 by omega,
    show j + 9 - 4 = j + 5 by omega, show j + 9 - 5 = j + 4 by omega,
    show ¬ (j + 8 = 0) by omega, show ¬ (j + 7 = 0) by omega,
    show ¬ (j + 6 = 0) by omega, show ¬ (j + 5 = 0) by omega, show ¬ (j + 4 = 0) by omega,
    show ¬ (j + 9 = 2) by omega, show ¬ (j + 9 = 3) by omega, show ¬ (j + 9 = 4) by omega,
    show ¬ (j + 9 = 5) by omega, show ¬ (j + 9 = 6) by omega, show ¬ (j + 9 = 7) by omega,
    show ¬ (j + 9 = 8) by omega, if_true, if_false]
  rw [a_recQ j]
  ring

end OMA.S_oeis_a188788_gf.Sol2

theorem OMA.solution : type_of% @OMA.S_oeis_a188788_gf.main :=
  ⟨OMA.S_oeis_a188788_gf.Sol2.gen_fun, OMA.S_oeis_a188788_gf.Sol2.recurrence⟩
