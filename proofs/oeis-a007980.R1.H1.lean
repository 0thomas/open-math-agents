import OMAReductions.R_oeis_a007980_R1

open Finset

-- Step oeis-a007980.R1.H1: hypothesis H1 of reduction oeis-a007980.R1.
-- Vendors the merged root proof proofs/oeis-a007980.lean verbatim (OMA.solution -> OMA.root;
-- statement import dropped because OMAReductions.R_oeis_a007980_R1 already imports it).
-- All credit for the mathematics goes to the original proof author. 
/-!
# The maximum number of regions cut out by cevians

The geometric arrangement lemmas below are adapted, with credit, from
@rodolfoquint's public contribution to OEIS A000212 in
https://github.com/lefttosolve2/open-math-agents/pull/37365, commit
7a6f852ff9a7803b21dc46306be841ad192b996a. The source definitions of a cevian
and its point set in that contribution come from @justusklocke-cloud.
The extremal argument is due to Sela Fried, Journal of Integer Sequences
29 (2026), Article 26.1.8.

This proof uses just the standard triangle. It also handles repeated
cevians and identifies the OEIS recurrence with the exact extremal count.
-/

namespace OMA.Gx

structure G (w : Fin 3 → ℝ × ℝ) where
  v : Fin 3
  e : ℝ × ℝ
  m : e ∈ openSegment ℝ (w (v + 1)) (w (v + 2))

def G.Rw {w : Fin 3 → ℝ × ℝ} (c : G w) : Set (ℝ × ℝ) :=
  segment ℝ (w c.v) c.e

lemma Qd (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

def C : Fin 3 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)

def o : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

lemma Rv : IsOpen o := by
  have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have h3 : IsOpen {p : ℝ × ℝ | p.1 + p.2 < 1} :=
    isOpen_lt (continuous_fst.add continuous_snd) continuous_const
  exact h1.inter (h2.inter h3)

lemma Rq : Convex ℝ o := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp1, hp2, hp3⟩
  rcases hq with ⟨hq1, hq2, hq3⟩
  refine ⟨?_, ?_, ?_⟩
  · change 0 < a * p.1 + b * q.1
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_mul, zero_add]
      have hb1 : b = 1 := by linarith
      rw [hb1, one_mul]; exact hq1
    · nlinarith
  · change 0 < a * p.2 + b * q.2
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_mul, zero_add]
      have hb1 : b = 1 := by linarith
      rw [hb1, one_mul]; exact hq2
    · nlinarith
  · change (a * p.1 + b * q.1) + (a * p.2 + b * q.2) < 1
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith

noncomputable def Qx {n : ℕ} (c : Fin n → G C) : ℕ∞ :=
  ENat.card (ConnectedComponents ↥(o \ ⋃ i, (c i).Rw))

/-!
## 2. Coordinates, line equations, and pairwise intersections on the standard triangle
-/

def X (c : G C) : ℝ :=
  match c.v with
  | 0 => c.e.2
  | 1 => c.e.2
  | 2 => c.e.1

lemma l (c : G C) :
    0 < X c ∧ X c < 1 ∧
      c.e = match c.v with
        | 0 => (1 - X c, X c)
        | 1 => (0, X c)
        | 2 => (X c, 0) := by
  obtain ⟨u, v, hu, hv, huv, hpt⟩ := c.m
  have hv_cases : c.v = 0 ∨ c.v = 1 ∨ c.v = 2 := Qd c.v
  rcases hv_cases with h | h | h
  · rw [h] at hpt
    have hpt' : ((u : ℝ), (v : ℝ)) = c.e := by
      simpa [C] using hpt
    have h1 : c.e.1 = u := congrArg Prod.fst hpt'.symm
    have h2 : c.e.2 = v := congrArg Prod.snd hpt'.symm
    have hp : X c = v := by simp [X, h, h2]
    rw [h, hp]
    refine ⟨hv, by linarith, ?_⟩
    ext
    · simp [h1]; linarith
    · simp [h2]
  · rw [h] at hpt
    have hpt' : ((0 : ℝ), (u : ℝ)) = c.e := by
      simpa [C] using hpt
    have h1 : c.e.1 = 0 := congrArg Prod.fst hpt'.symm
    have h2 : c.e.2 = u := congrArg Prod.snd hpt'.symm
    have hp : X c = u := by simp [X, h, h2]
    rw [h, hp]
    refine ⟨hu, by linarith, ?_⟩
    ext
    · simp [h1]
    · simp [h2]
  · rw [h] at hpt
    have hpt' : ((v : ℝ), (0 : ℝ)) = c.e := by
      simpa [C] using hpt
    have h1 : c.e.1 = v := congrArg Prod.fst hpt'.symm
    have h2 : c.e.2 = 0 := congrArg Prod.snd hpt'.symm
    have hp : X c = v := by simp [X, h, h1]
    rw [h, hp]
    refine ⟨hv, by linarith, ?_⟩
    ext
    · simp [h1]
    · simp [h2]

lemma Rt {c₁ c₂ : G C}
    (hv : c₁.v = c₂.v) (hp : X c₁ = X c₂) : c₁ = c₂ := by
  have h1 := (l c₁).2.2
  have h2 := (l c₂).2.2
  have hend : c₁.e = c₂.e := by
    rw [h1, h2, hv, hp]
  cases c₁; cases c₂
  simp only at hv hend
  subst hv; subst hend; rfl

def W (v : Fin 3) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : G C where
  v := v
  e := match v with
    | 0 => (1 - t, t)
    | 1 => (0, t)
    | 2 => (t, 0)
  m := by
    fin_cases v
    · refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
      ext <;> simp [C]
    · refine ⟨t, 1 - t, ht0, by linarith, by ring, ?_⟩
      ext <;> simp [C]
    · refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
      ext <;> simp [C]

lemma Qa (v : Fin 3) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    X (W v t ht0 ht1) = t := by
  fin_cases v <;> rfl

def A (c : G C) (p : ℝ × ℝ) : ℝ :=
  match c.v with
  | 0 => X c * p.1 - (1 - X c) * p.2
  | 1 => X c * (1 - p.1) - p.2
  | 2 => X c * (1 - p.2) - p.1

lemma Ql (c : G C) (p q : ℝ × ℝ) (s : ℝ) :
    A c ((1 - s) • p + s • q) = (1 - s) * A c p + s * A c q := by
  unfold A
  cases c.v using Fin.cases with
  | zero => simp; ring
  | succ i =>
    cases i using Fin.cases with
    | zero => simp; ring
    | succ j =>
      cases j using Fin.cases with
      | zero => simp; ring
      | succ k => exact Fin.elim0 k

lemma Qu (c : G C) : Continuous (A c) := by
  unfold A
  cases c.v using Fin.cases with
  | zero => fun_prop
  | succ i =>
    cases i using Fin.cases with
    | zero => fun_prop
    | succ j =>
      cases j using Fin.cases with
      | zero => fun_prop
      | succ k => exact Fin.elim0 k

lemma Rp (c : G C) :
    ∃ v : ℝ × ℝ, ∀ p (ε : ℝ), A c (p + ε • v) = A c p + ε := by
  unfold A
  cases c.v using Fin.cases with
  | zero => refine ⟨(1, -1), fun p ε => ?_⟩; simp; ring
  | succ i =>
    cases i using Fin.cases with
    | zero => refine ⟨(0, -1), fun p ε => ?_⟩; simp; ring
    | succ j =>
      cases j using Fin.cases with
      | zero => refine ⟨(-1, 0), fun p ε => ?_⟩; simp; ring
      | succ k => exact Fin.elim0 k

def E (c : G C) (s : ℝ) : ℝ × ℝ :=
  (1 - s) • C c.v + s • c.e

def w (c : G C) (p : ℝ × ℝ) : ℝ :=
  match c.v with
  | 0 => p.1 + p.2
  | 1 => 1 - p.1
  | 2 => 1 - p.2

lemma Qe (c : G C) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    E c s ∈ o ∧ A c (E c s) = 0 := by
  obtain ⟨ht0, ht1, hend⟩ := l c
  have hv : c.v = 0 ∨ c.v = 1 ∨ c.v = 2 := Qd c.v
  rcases hv with h | h | h
  · rw [E, A, hend, h]
    simp only [C, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, zero_add]
    refine ⟨⟨by nlinarith, by nlinarith, by nlinarith⟩, by ring⟩
  · rw [E, A, hend, h]
    simp only [C, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add]
    refine ⟨⟨by linarith, by nlinarith, by nlinarith⟩, by ring⟩
  · rw [E, A, hend, h]
    simp only [C, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add]
    refine ⟨⟨by nlinarith, by linarith, by nlinarith⟩, by ring⟩

lemma Qy (c : G C) (s : ℝ) :
    w c (E c s) = s := by
  obtain ⟨_, _, hend⟩ := l c
  have hv : c.v = 0 ∨ c.v = 1 ∨ c.v = 2 := Qd c.v
  rcases hv with h | h | h
  · rw [w, E, hend, h]; simp [C]; ring
  · rw [w, E, hend, h]; simp [C]
  · rw [w, E, hend, h]; simp [C]

lemma Rh (c : G C) : Function.Injective (E c) := by
  intro s₁ s₂ h
  have := congrArg (w c) h
  simpa [Qy] using this

lemma Y {c : G C} {p : ℝ × ℝ}
    (hp : p ∈ o) (h0 : A c p = 0) :
    0 < w c p ∧ w c p < 1 ∧ E c (w c p) = p := by
  obtain ⟨_, _, hend⟩ := l c
  rcases hp with ⟨hp1, hp2, hp3⟩
  have hv : c.v = 0 ∨ c.v = 1 ∨ c.v = 2 := Qd c.v
  rcases hv with h | h | h
  · rw [A, h] at h0
    rw [w, E, hend, h]
    refine ⟨by linarith, by linarith, ?_⟩
    ext <;> simp [C] <;> linarith
  · rw [A, h] at h0
    rw [w, E, hend, h]
    refine ⟨by linarith, by linarith, ?_⟩
    ext <;> simp [C] <;> linarith
  · rw [A, h] at h0
    rw [w, E, hend, h]
    refine ⟨by linarith, by linarith, ?_⟩
    ext <;> simp [C] <;> linarith

lemma Qo {c : G C} {p : ℝ × ℝ} (hp : p ∈ o) :
    p ∈ c.Rw ↔ A c p = 0 := by
  constructor
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    have hu' : u = 1 - v := by linarith
    rw [hu']
    have h1 : (1 - v) • C c.v + v • c.e = E c v := rfl
    rw [h1]
    obtain ⟨_, _, hend⟩ := l c
    have hvc : c.v = 0 ∨ c.v = 1 ∨ c.v = 2 := Qd c.v
    rcases hvc with h | h | h <;> (rw [A, E, hend, h]; simp [C]; ring)
  · intro h0
    obtain ⟨hs0, hs1, hray⟩ := Y hp h0
    refine ⟨1 - w c p, w c p, by linarith, hs0.le, by ring, hray⟩

lemma Qf {c₁ c₂ : G C}
    (hv : c₁.v = c₂.v) (hne : c₁ ≠ c₂) {p : ℝ × ℝ} (hp : p ∈ o) :
    ¬ (p ∈ c₁.Rw ∧ p ∈ c₂.Rw) := by
  rintro ⟨h1, h2⟩
  rw [Qo hp] at h1 h2
  have hne_p : X c₁ ≠ X c₂ := fun heq => hne (Rt hv heq)
  rcases hp with ⟨hp1, hp2, hp3⟩
  have hvc : c₁.v = 0 ∨ c₁.v = 1 ∨ c₁.v = 2 := Qd c₁.v
  rcases hvc with h | h | h
  · have h' : c₂.v = 0 := hv.symm.trans h
    rw [A, h] at h1; rw [A, h'] at h2
    have : (X c₁ - X c₂) * (p.1 + p.2) = 0 := by linarith
    rcases mul_eq_zero.mp this with ha | hb
    · exact hne_p (sub_eq_zero.mp ha)
    · linarith
  · have h' : c₂.v = 1 := hv.symm.trans h
    rw [A, h] at h1; rw [A, h'] at h2
    have : (X c₁ - X c₂) * (1 - p.1) = 0 := by linarith
    rcases mul_eq_zero.mp this with ha | hb
    · exact hne_p (sub_eq_zero.mp ha)
    · linarith
  · have h' : c₂.v = 2 := hv.symm.trans h
    rw [A, h] at h1; rw [A, h'] at h2
    have : (X c₁ - X c₂) * (1 - p.2) = 0 := by linarith
    rcases mul_eq_zero.mp this with ha | hb
    · exact hne_p (sub_eq_zero.mp ha)
    · linarith

lemma Qq {c₁ c₂ : G C}
    (h1 : c₁.v = 0) (h2 : c₂.v = 1) :
    ∃! p : ℝ × ℝ, p ∈ o ∧ p ∈ c₁.Rw ∧ p ∈ c₂.Rw := by
  set a := X c₁
  set b := X c₂
  obtain ⟨ha0, ha1, _⟩ := l c₁
  obtain ⟨hb0, hb1, _⟩ := l c₂
  set D := a + (1 - a) * b
  have hD : 0 < D := by nlinarith
  refine ⟨((1 - a) * b / D, a * b / D), ?_, ?_⟩
  · have htri : ((1 - a) * b / D, a * b / D) ∈ o := by
      refine ⟨div_pos (by nlinarith) hD, div_pos (by nlinarith) hD, ?_⟩
      rw [← add_div, div_lt_one hD]
      dsimp only [D]; nlinarith
    refine ⟨htri, (Qo htri).mpr ?_, (Qo htri).mpr ?_⟩
    · rw [A, h1]; field_simp [hD.ne']; dsimp only [a, b, D]; ring
    · rw [A, h2]; field_simp [hD.ne']; dsimp only [a, b, D]; ring
  · rintro ⟨x, y⟩ ⟨htri, hx1, hx2⟩
    rw [Qo htri, A, h1] at hx1
    rw [Qo htri, A, h2] at hx2
    ext
    · change x = (1 - a) * b / D
      rw [eq_div_iff hD.ne']
      dsimp only [a, b, D] at hx1 hx2 ⊢; nlinarith
    · change y = a * b / D
      rw [eq_div_iff hD.ne']
      dsimp only [a, b, D] at hx1 hx2 ⊢; nlinarith

lemma Qr {c₁ c₂ : G C}
    (h1 : c₁.v = 0) (h2 : c₂.v = 2) :
    ∃! p : ℝ × ℝ, p ∈ o ∧ p ∈ c₁.Rw ∧ p ∈ c₂.Rw := by
  set a := X c₁
  set b := X c₂
  obtain ⟨ha0, ha1, _⟩ := l c₁
  obtain ⟨hb0, hb1, _⟩ := l c₂
  set D := (1 - a) + a * b
  have hD : 0 < D := by nlinarith
  refine ⟨((1 - a) * b / D, a * b / D), ?_, ?_⟩
  · have htri : ((1 - a) * b / D, a * b / D) ∈ o := by
      refine ⟨div_pos (by nlinarith) hD, div_pos (by nlinarith) hD, ?_⟩
      rw [← add_div, div_lt_one hD]
      dsimp only [D]; nlinarith
    refine ⟨htri, (Qo htri).mpr ?_, (Qo htri).mpr ?_⟩
    · rw [A, h1]; field_simp [hD.ne']; dsimp only [a, b, D]; ring
    · rw [A, h2]; field_simp [hD.ne']; dsimp only [a, b, D]; ring
  · rintro ⟨x, y⟩ ⟨htri, hx1, hx2⟩
    rw [Qo htri, A, h1] at hx1
    rw [Qo htri, A, h2] at hx2
    ext
    · change x = (1 - a) * b / D
      rw [eq_div_iff hD.ne']
      dsimp only [a, b, D] at hx1 hx2 ⊢; nlinarith
    · change y = a * b / D
      rw [eq_div_iff hD.ne']
      dsimp only [a, b, D] at hx1 hx2 ⊢; nlinarith

lemma Qs {c₁ c₂ : G C}
    (h1 : c₁.v = 1) (h2 : c₂.v = 2) :
    ∃! p : ℝ × ℝ, p ∈ o ∧ p ∈ c₁.Rw ∧ p ∈ c₂.Rw := by
  set a := X c₁
  set b := X c₂
  obtain ⟨ha0, ha1, _⟩ := l c₁
  obtain ⟨hb0, hb1, _⟩ := l c₂
  set D := 1 - a * b
  have hD : 0 < D := by nlinarith
  refine ⟨(b * (1 - a) / D, a * (1 - b) / D), ?_, ?_⟩
  · have htri : (b * (1 - a) / D, a * (1 - b) / D) ∈ o := by
      refine ⟨div_pos (by nlinarith) hD, div_pos (by nlinarith) hD, ?_⟩
      rw [← add_div, div_lt_one hD]
      dsimp only [D]; nlinarith
    refine ⟨htri, (Qo htri).mpr ?_, (Qo htri).mpr ?_⟩
    · rw [A, h1]; field_simp [hD.ne']; dsimp only [a, b, D]; ring
    · rw [A, h2]; field_simp [hD.ne']; dsimp only [a, b, D]; ring
  · rintro ⟨x, y⟩ ⟨htri, hx1, hx2⟩
    rw [Qo htri, A, h1] at hx1
    rw [Qo htri, A, h2] at hx2
    ext
    · change x = b * (1 - a) / D
      rw [eq_div_iff hD.ne']
      dsimp only [a, b, D] at hx1 hx2 ⊢; nlinarith
    · change y = a * (1 - b) / D
      rw [eq_div_iff hD.ne']
      dsimp only [a, b, D] at hx1 hx2 ⊢; nlinarith

lemma Qn {c₁ c₂ : G C} (hv : c₁.v ≠ c₂.v) :
    ∃! p : ℝ × ℝ, p ∈ o ∧ p ∈ c₁.Rw ∧ p ∈ c₂.Rw := by
  have h1 : c₁.v = 0 ∨ c₁.v = 1 ∨ c₁.v = 2 := Qd c₁.v
  have h2 : c₂.v = 0 ∨ c₂.v = 1 ∨ c₂.v = 2 := Qd c₂.v
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · exact (hv (h1.trans h2.symm)).elim
  · exact Qq h1 h2
  · exact Qr h1 h2
  · obtain ⟨p, ⟨ht, hp2, hp1⟩, huniq⟩ := Qq h2 h1
    exact ⟨p, ⟨ht, hp1, hp2⟩, fun q ⟨hq, hq1, hq2⟩ => huniq q ⟨hq, hq2, hq1⟩⟩
  · exact (hv (h1.trans h2.symm)).elim
  · exact Qs h1 h2
  · obtain ⟨p, ⟨ht, hp2, hp1⟩, huniq⟩ := Qr h2 h1
    exact ⟨p, ⟨ht, hp1, hp2⟩, fun q ⟨hq, hq1, hq2⟩ => huniq q ⟨hq, hq2, hq1⟩⟩
  · obtain ⟨p, ⟨ht, hp2, hp1⟩, huniq⟩ := Qs h2 h1
    exact ⟨p, ⟨ht, hp1, hp2⟩, fun q ⟨hq, hq1, hq2⟩ => huniq q ⟨hq, hq2, hq1⟩⟩
  · exact (hv (h1.trans h2.symm)).elim

noncomputable def Qi (c₁ c₂ : G C) : ℝ × ℝ :=
  if h : c₁.v ≠ c₂.v then (Qn h).choose else (0, 0)

lemma Rd {c₁ c₂ : G C} (h : c₁.v ≠ c₂.v) :
    Qi c₁ c₂ ∈ o ∧ Qi c₁ c₂ ∈ c₁.Rw ∧ Qi c₁ c₂ ∈ c₂.Rw := by
  rw [Qi, dif_pos h]
  exact (Qn h).choose_spec.1

lemma Qg {c₁ c₂ : G C} {p : ℝ × ℝ}
    (h : c₁.v ≠ c₂.v) (hp : p ∈ o) (h1 : p ∈ c₁.Rw) (h2 : p ∈ c₂.Rw) :
    p = Qi c₁ c₂ := by
  rw [Qi, dif_pos h]
  exact (Qn h).choose_spec.2 p ⟨hp, h1, h2⟩

lemma Rb {c d : G C} (hne : c ≠ d)
    {s₁ t s₂ : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hs₁ : s₁ < t) (hs₂ : t < s₂)
    (hzero : A d (E c t) = 0) :
    (decide (0 < A d (E c s₁))) ≠
      (decide (0 < A d (E c s₂))) := by
  set a := A d c.e - A d (C c.v)
  have hlin : ∀ s : ℝ, A d (E c s) = a * (s - t) := by
    intro s
    have h1 := Ql d (C c.v) c.e s
    have h2 := Ql d (C c.v) c.e t
    change A d (E c s) = _ at h1
    change A d (E c t) = _ at h2
    dsimp only [a]; linarith
  have ha : a ≠ 0 := by
    intro ha0
    have ht_mem := Qe c ht0 ht1
    have hmid_mem := Qe c (show 0 < t / 2 by linarith) (show t / 2 < 1 by linarith)
    have hdt : E c t ∈ d.Rw := (Qo ht_mem.1).mpr hzero
    have hdm : E c (t / 2) ∈ d.Rw :=
      (Qo hmid_mem.1).mpr (by rw [hlin, ha0, zero_mul])
    have hct : E c t ∈ c.Rw := (Qo ht_mem.1).mpr ht_mem.2
    have hcm : E c (t / 2) ∈ c.Rw := (Qo hmid_mem.1).mpr hmid_mem.2
    by_cases hv : c.v = d.v
    · exact Qf hv hne ht_mem.1 ⟨hct, hdt⟩
    · have heq1 := Qg hv ht_mem.1 hct hdt
      have heq2 := Qg hv hmid_mem.1 hcm hdm
      have hinj := Rh c (heq1.trans heq2.symm)
      linarith
  rw [hlin s₁, hlin s₂]
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have h1 : 0 < a * (s₁ - t) := by nlinarith
    have h2 : ¬ (0 < a * (s₂ - t)) := by nlinarith
    simp [h1, h2]
  · have h1 : ¬ (0 < a * (s₁ - t)) := by nlinarith
    have h2 : 0 < a * (s₂ - t) := by nlinarith
    simp [h1, h2]

/-!
## 3. Hyperplane arrangement regions via sign vectors
-/

def K (S : Finset (G C)) : Set (ℝ × ℝ) :=
  o \ ⋃ c ∈ S, c.Rw

noncomputable def J (S : Finset (G C)) (p : ℝ × ℝ) : S → Bool :=
  fun c => decide (0 < A c.1 p)

noncomputable def L (S : Finset (G C)) : Finset (S → Bool) := by
  classical
  exact univ.filter (fun σ => ∃ p ∈ K S, J S p = σ)

lemma Rr {S : Finset (G C)} {p : ℝ × ℝ} :
    p ∈ K S ↔ p ∈ o ∧ ∀ c ∈ S, A c p ≠ 0 := by
  simp only [K, Set.mem_diff, Set.mem_iUnion, not_exists]
  constructor
  · rintro ⟨hp, hno⟩
    exact ⟨hp, fun c hc h0 => hno c hc ((Qo hp).mpr h0)⟩
  · rintro ⟨hp, hno⟩
    exact ⟨hp, fun c hc hmem => hno c hc ((Qo hp).mp hmem)⟩

lemma Qt (S : Finset (G C)) (σ : S → Bool) :
    IsOpen {p : ℝ × ℝ | p ∈ K S ∧ J S p = σ} := by
  have heq : {p : ℝ × ℝ | p ∈ K S ∧ J S p = σ} =
      o ∩ ⋂ c : S, if σ c then {p | 0 < A c.1 p} else {p | A c.1 p < 0} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Rr]
    constructor
    · rintro ⟨⟨hp, hnz⟩, hsig⟩
      refine ⟨hp, fun c => ?_⟩
      have hsc : decide (0 < A c.1 p) = σ c := congrFun hsig c
      cases hval : σ c
      · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_setOf_eq]
        rw [hval, decide_eq_false_iff_not] at hsc
        exact lt_of_le_of_ne (not_lt.mp hsc) (hnz c.1 c.2)
      · simp only [↓reduceIte, Set.mem_setOf_eq]
        rw [hval, decide_eq_true_eq] at hsc
        exact hsc
    · rintro ⟨hp, hall⟩
      refine ⟨⟨hp, fun c hc => ?_⟩, funext fun c => ?_⟩
      · have h := hall ⟨c, hc⟩
        cases hval : σ ⟨c, hc⟩ <;> simp only [hval, Bool.false_eq_true, ↓reduceIte, Set.mem_setOf_eq] at h
        · exact ne_of_lt h
        · exact ne_of_gt h
      · have h := hall c
        cases hval : σ c <;> simp only [hval, Bool.false_eq_true, ↓reduceIte, Set.mem_setOf_eq] at h
        · simp [J, not_lt.mpr h.le]
        · simp [J, h]
  rw [heq]
  refine Rv.inter (isOpen_iInter_of_finite fun c => ?_)
  cases σ c
  · exact isOpen_lt (Qu c.1) continuous_const
  · exact isOpen_lt continuous_const (Qu c.1)

lemma Qw (S : Finset (G C)) (σ : S → Bool) :
    Convex ℝ {p : ℝ × ℝ | p ∈ K S ∧ J S p = σ} := by
  intro p ⟨hp, hsp⟩ q ⟨hq, hsq⟩ a b ha hb hab
  have hp_tri := (Rr.mp hp).1
  have hq_tri := (Rr.mp hq).1
  have htri : a • p + b • q ∈ o := Rq hp_tri hq_tri ha hb hab
  have ha' : a = 1 - b := by linarith
  have hlin : ∀ c : S, A c.1 (a • p + b • q) = a * A c.1 p + b * A c.1 q := by
    intro c
    rw [ha', Ql]
  have hsign : ∀ c : S,
      (σ c = true → 0 < A c.1 (a • p + b • q)) ∧
      (σ c = false → A c.1 (a • p + b • q) < 0) := by
    intro c
    have hp_c := congrFun hsp c
    have hq_c := congrFun hsq c
    dsimp only [J] at hp_c hq_c
    have hp_nz := (Rr.mp hp).2 c.1 c.2
    have hq_nz := (Rr.mp hq).2 c.1 c.2
    rw [hlin c]
    constructor
    · intro ht
      rw [ht, decide_eq_true_eq] at hp_c hq_c
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · nlinarith
    · intro hf
      rw [hf, decide_eq_false_iff_not] at hp_c hq_c
      have hp_lt : A c.1 p < 0 := lt_of_le_of_ne (not_lt.mp hp_c) hp_nz
      have hq_lt : A c.1 q < 0 := lt_of_le_of_ne (not_lt.mp hq_c) hq_nz
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · nlinarith
  refine ⟨Rr.mpr ⟨htri, fun c hc => ?_⟩, funext fun c => ?_⟩
  · cases hval : σ ⟨c, hc⟩
    · exact ne_of_lt ((hsign ⟨c, hc⟩).2 hval)
    · exact ne_of_gt ((hsign ⟨c, hc⟩).1 hval)
  · cases hval : σ c
    · simp [J, not_lt.mpr ((hsign c).2 hval).le]
    · simp [J, (hsign c).1 hval]

lemma Qz (S : Finset (G C)) :
    ENat.card (ConnectedComponents ↥(K S)) = ((L S).card : ℕ∞) := by
  classical
  have hclopen : ∀ σ : S → Bool,
      IsClopen {x : ↥(K S) | J S x.1 = σ} := by
    intro σ
    refine ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff]
      have hcompl : ({x : ↥(K S) | J S x.1 = σ})ᶜ =
          ⋃ τ : {τ : S → Bool // τ ≠ σ}, {x : ↥(K S) | J S x.1 = τ.1} := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_iUnion]
        constructor
        · intro hne; exact ⟨⟨J S x.1, hne⟩, rfl⟩
        · rintro ⟨⟨τ, hne⟩, h⟩; exact h ▸ hne
      rw [hcompl]
      refine isOpen_iUnion fun τ => ?_
      have hsub : {x : ↥(K S) | J S x.1 = τ.1} =
          Subtype.val ⁻¹' {p : ℝ × ℝ | p ∈ K S ∧ J S p = τ.1} := by
        ext x; simp [x.2]
      rw [hsub]
      exact (Qt S τ.1).preimage continuous_subtype_val
    · have hsub : {x : ↥(K S) | J S x.1 = σ} =
          Subtype.val ⁻¹' {p : ℝ × ℝ | p ∈ K S ∧ J S p = σ} := by
        ext x; simp [x.2]
      rw [hsub]
      exact (Qt S σ).preimage continuous_subtype_val
  have hwd : ∀ x y : ↥(K S),
      connectedComponent x = connectedComponent y → J S x.1 = J S y.1 := by
    intro x y hxy
    have hmem : y ∈ connectedComponent x := hxy ▸ mem_connectedComponent
    have hsub : connectedComponent x ⊆ {z : ↥(K S) | J S z.1 = J S x.1} :=
      (hclopen (J S x.1)).connectedComponent_subset (by simp)
    exact (hsub hmem).symm
  let toFun : ConnectedComponents ↥(K S) → ↥(L S) :=
    Quotient.lift
      (fun x : ↥(K S) =>
        (⟨J S x.1, by
          simp only [L, mem_filter, mem_univ, true_and]
          exact ⟨x.1, x.2, rfl⟩⟩ : ↥(L S)))
      (fun x y hxy => Subtype.ext (hwd x y hxy))
  have hbij : Function.Bijective toFun := by
    constructor
    · intro a b hab
      refine Quotient.inductionOn₂ a b (fun x y h => ?_) hab
      have hsig : J S x.1 = J S y.1 := congrArg Subtype.val h
      apply Quotient.sound
      change connectedComponent x = connectedComponent y
      let F : Set (ℝ × ℝ) := {p | p ∈ K S ∧ J S p = J S x.1}
      have hFsub : F ⊆ K S := fun p hp => hp.1
      have hFconn : IsPreconnected F := (Qw S (J S x.1)).isPreconnected
      let F' : Set ↥(K S) := Subtype.val ⁻¹' F
      have hF'conn : IsPreconnected F' := by
        rw [Topology.IsInducing.subtypeVal.isPreconnected_image.symm]
        have himg : Subtype.val '' F' = F := by
          ext p
          simp only [F', Set.mem_image, Set.mem_preimage, Subtype.exists]
          constructor
          · rintro ⟨q, _, hq, rfl⟩; exact hq
          · intro hp; exact ⟨p, hFsub hp, hp, rfl⟩
        rw [himg]; exact hFconn
      have hxF : x ∈ F' := ⟨x.2, rfl⟩
      have hyF : y ∈ F' := ⟨y.2, hsig.symm⟩
      exact connectedComponent_eq (hF'conn.subset_connectedComponent hxF hyF)
    · rintro ⟨σ, hσ⟩
      simp only [L, mem_filter, mem_univ, true_and] at hσ
      obtain ⟨p, hp, hsig⟩ := hσ
      refine ⟨ConnectedComponents.mk ⟨p, hp⟩, Subtype.ext hsig⟩
  rw [ENat.card_congr (Equiv.ofBijective toFun hbij)]
  simp [ENat.card_eq_coe_fintype_card]

/-!
## 4. Zaslavsky insertion step
-/

noncomputable def Qj (S : Finset (G C)) (c : G C) : Finset (ℝ × ℝ) := by
  classical
  exact (S.filter (fun d => d.v ≠ c.v)).image (Qi c)

lemma Z {S : Finset (G C)} {c : G C} (hc : c ∉ S) {p : ℝ × ℝ} :
    p ∈ Qj S c ↔ p ∈ o ∧ p ∈ c.Rw ∧ ∃ d ∈ S, p ∈ d.Rw := by
  classical
  simp only [Qj, mem_image, mem_filter]
  constructor
  · rintro ⟨d, ⟨hdS, hdv⟩, rfl⟩
    obtain ⟨ht, hcp, hdp⟩ := Rd hdv.symm
    exact ⟨ht, hcp, d, hdS, hdp⟩
  · rintro ⟨ht, hcp, d, hdS, hdp⟩
    have hne : c ≠ d := fun heq => hc (heq ▸ hdS)
    have hdv : d.v ≠ c.v := fun heq =>
      Qf heq.symm hne ht ⟨hcp, hdp⟩
    exact ⟨d, ⟨hdS, hdv⟩, (Qg hdv.symm ht hcp hdp).symm⟩

noncomputable def Qc (S : Finset (G C)) (c : G C) : Finset ℝ := by
  classical
  exact (Qj S c).image (w c)

lemma Rm {S : Finset (G C)} {c : G C} (hc : c ∉ S) :
    (Qc S c).card = (Qj S c).card := by
  classical
  unfold Qc
  refine card_image_of_injOn ?_
  intro p hp q hq heq
  have hp' := (Z hc).mp hp
  have hq' := (Z hc).mp hq
  have h1 := (Y hp'.1 ((Qo hp'.1).mp hp'.2.1)).2.2
  have h2 := (Y hq'.1 ((Qo hq'.1).mp hq'.2.1)).2.2
  rw [← h1, ← h2, heq]

lemma Ri {S : Finset (G C)} {c : G C} (hc : c ∉ S)
    {t : ℝ} (ht : t ∈ Qc S c) : 0 < t ∧ t < 1 := by
  classical
  rw [Qc, mem_image] at ht
  obtain ⟨p, hp, rfl⟩ := ht
  have hp' := (Z hc).mp hp
  have h := Y hp'.1 ((Qo hp'.1).mp hp'.2.1)
  exact ⟨h.1, h.2.1⟩

lemma Qb {S : Finset (G C)} {c : G C} (hc : c ∉ S)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    E c s ∈ K S ↔ s ∉ Qc S c := by
  classical
  have hray := Qe c hs0 hs1
  have hcp : E c s ∈ c.Rw := (Qo hray.1).mpr hray.2
  rw [Rr]
  constructor
  · intro ⟨_, hnz⟩ hmem
    rw [Qc, mem_image] at hmem
    obtain ⟨p, hp, heq⟩ := hmem
    have hp' := (Z hc).mp hp
    have hpr : E c (w c p) = p :=
      (Y hp'.1 ((Qo hp'.1).mp hp'.2.1)).2.2
    rw [heq] at hpr
    obtain ⟨d, hdS, hdp⟩ := hp'.2.2
    rw [← hpr] at hdp
    exact hnz d hdS ((Qo hray.1).mp hdp)
  · intro hnot
    refine ⟨hray.1, fun d hdS h0 => hnot ?_⟩
    have hdp : E c s ∈ d.Rw := (Qo hray.1).mpr h0
    have hp : E c s ∈ Qj S c :=
      (Z hc).mpr ⟨hray.1, hcp, d, hdS, hdp⟩
    rw [Qc, mem_image]
    exact ⟨E c s, hp, Qy c s⟩

lemma Rk : ∀ (n : ℕ) (T : Finset ℝ) (lo hi : ℝ),
    lo < hi → T.card = n → (∀ t ∈ T, lo < t ∧ t < hi) →
    ∀ k : ℕ, k ≤ n →
      ∃ s : ℝ, lo < s ∧ s < hi ∧ s ∉ T ∧ (T.filter (· < s)).card = k := by
  intro n
  induction n with
  | zero =>
    intro T lo hi hlohi hcard _ k hk
    have hT : T = ∅ := card_eq_zero.mp hcard
    have hk0 : k = 0 := by omega
    subst hT; subst hk0
    exact ⟨(lo + hi) / 2, by linarith, by linarith, by simp, by simp⟩
  | succ n ih =>
    intro T lo hi hlohi hcard hT k hk
    have hne : T.Nonempty := card_pos.mp (by omega)
    set m := T.max' hne
    have hm_mem : m ∈ T := max'_mem T hne
    have hm_le : ∀ x ∈ T, x ≤ m := fun x hx => le_max' T x hx
    have hm_Ioo := hT m hm_mem
    set V := T.erase m
    have hV_card : V.card = n := by
      rw [card_erase_of_mem hm_mem, hcard]; omega
    have hV_Ioo : ∀ x ∈ V, lo < x ∧ x < m := fun x hx =>
      ⟨(hT x (mem_of_mem_erase hx)).1,
       lt_of_le_of_ne (hm_le x (mem_of_mem_erase hx)) (ne_of_mem_erase hx)⟩
    by_cases hkn : k = n + 1
    · subst hkn
      refine ⟨(m + hi) / 2, by linarith, by linarith, ?_, ?_⟩
      · intro hmem
        have := hm_le ((m + hi) / 2) hmem
        linarith
      · have hfilt : T.filter (· < (m + hi) / 2) = T := by
          apply filter_true_of_mem
          intro x hx
          have := hm_le x hx
          linarith
        rw [hfilt, hcard]
    · have hkle : k ≤ n := by omega
      obtain ⟨s, hsl, hsm, hsnotV, hscard⟩ := ih V lo m hm_Ioo.1 hV_card hV_Ioo k hkle
      refine ⟨s, hsl, lt_trans hsm hm_Ioo.2, ?_, ?_⟩
      · intro hsT
        by_cases heq : s = m
        · linarith
        · exact hsnotV (mem_erase.mpr ⟨heq, hsT⟩)
      · have hfilt : T.filter (· < s) = V.filter (· < s) := by
          ext x
          simp only [mem_filter, V, mem_erase]
          constructor
          · rintro ⟨hxT, hxs⟩
            exact ⟨⟨by linarith, hxT⟩, hxs⟩
          · rintro ⟨⟨_, hxT⟩, hxs⟩
            exact ⟨hxT, hxs⟩
        rw [hfilt, hscard]

noncomputable def Qh (S : Finset (G C)) (c : G C) :
    Finset (S → Bool) := by
  classical
  exact (L S).filter (fun σ =>
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ E c s ∈ K S ∧ J S (E c s) = σ)

lemma Rn {S : Finset (G C)} {c : G C} (hc : c ∉ S) :
    (Qh S c).card = (Qj S c).card + 1 := by
  classical
  set T := Qc S c
  have hT_Ioo : ∀ t ∈ T, 0 < t ∧ t < 1 := fun t ht => Ri hc ht
  have hT_card : T.card = (Qj S c).card := Rm hc
  have hex : ∀ k : Fin (T.card + 1),
      ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s ∉ T ∧ (T.filter (· < s)).card = k.val :=
    fun k => Rk T.card T 0 1 zero_lt_one rfl hT_Ioo k.val (Nat.le_of_lt_succ k.isLt)
  choose pts hpts_pos hpts_lt hpts_notT hpts_rank using hex
  let f : Fin (T.card + 1) → (S → Bool) := fun k => J S (E c (pts k))
  have hf_mem : ∀ k : Fin (T.card + 1), f k ∈ Qh S c := by
    intro k
    have hcomp : E c (pts k) ∈ K S :=
      (Qb hc (hpts_pos k) (hpts_lt k)).mpr (hpts_notT k)
    simp only [Qh, L, mem_filter, mem_univ, true_and]
    exact ⟨⟨E c (pts k), hcomp, rfl⟩, pts k, hpts_pos k, hpts_lt k, hcomp, rfl⟩
  have hdiff_of_between : ∀ {s₁ s₂ : ℝ},
      0 < s₁ → s₁ < 1 → 0 < s₂ → s₂ < 1 → s₁ ∉ T → s₂ ∉ T →
      (T.filter (· < s₁)).card < (T.filter (· < s₂)).card →
      J S (E c s₁) ≠ J S (E c s₂) := by
    intro s₁ s₂ hs₁0 hs₁1 hs₂0 hs₂1 hs₁T hs₂T hlt
    have hs12 : s₁ < s₂ := by
      by_contra hle
      push_neg at hle
      have hsub : T.filter (· < s₂) ⊆ T.filter (· < s₁) := by
        intro x hx
        rw [mem_filter] at hx ⊢
        exact ⟨hx.1, lt_of_lt_of_le hx.2 hle⟩
      exact absurd (card_le_card hsub) (not_le_of_gt hlt)
    have hsub : T.filter (· < s₁) ⊆ T.filter (· < s₂) := by
      intro x hx
      rw [mem_filter] at hx ⊢
      exact ⟨hx.1, lt_trans hx.2 hs12⟩
    have hssub : T.filter (· < s₁) ⊂ T.filter (· < s₂) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt⟩
    obtain ⟨t, ht2, ht1⟩ := exists_of_ssubset hssub
    rw [mem_filter] at ht1 ht2
    have htT : t ∈ T := ht2.1
    have ht_lt : t < s₂ := ht2.2
    have ht_gt : s₁ < t := by
      have hge : s₁ ≤ t := not_lt.mp (fun h => ht1 ⟨htT, h⟩)
      exact lt_of_le_of_ne hge (fun heq => hs₁T (heq ▸ htT))
    have htT' : t ∈ Qc S c := htT
    rw [Qc, mem_image] at htT'
    obtain ⟨p, hp, htp⟩ := htT'
    have hp' := (Z hc).mp hp
    have hray_t : E c t = p := by
      rw [← htp]
      exact (Y hp'.1 ((Qo hp'.1).mp hp'.2.1)).2.2
    obtain ⟨d, hdS, hdp⟩ := hp'.2.2
    have hne : c ≠ d := fun heq => hc (heq ▸ hdS)
    have hzero : A d (E c t) = 0 := by
      rw [hray_t]
      exact (Qo hp'.1).mp hdp
    have htIoo := hT_Ioo t htT
    intro heq
    have hcon := congrFun heq ⟨d, hdS⟩
    exact Rb hne htIoo.1 htIoo.2 ht_gt ht_lt hzero hcon
  have hsame_of_rank_eq : ∀ {s₁ s₂ : ℝ},
      0 < s₁ → s₁ < 1 → 0 < s₂ → s₂ < 1 → s₁ ∉ T → s₂ ∉ T →
      (T.filter (· < s₁)).card = (T.filter (· < s₂)).card →
      J S (E c s₁) = J S (E c s₂) := by
    intro s₁ s₂ hs₁0 hs₁1 hs₂0 hs₂1 hs₁T hs₂T hrank
    have hno_between : ∀ {a b : ℝ}, a < b →
        (T.filter (· < a)).card = (T.filter (· < b)).card →
        ∀ t ∈ T, ¬ (a < t ∧ t < b) := by
      intro a b hab heq t ht ⟨hat, htb⟩
      have hsub : T.filter (· < a) ⊆ T.filter (· < b) := by
        intro x hx; rw [mem_filter] at hx ⊢; exact ⟨hx.1, lt_trans hx.2 hab⟩
      have hne : T.filter (· < a) ≠ T.filter (· < b) := by
        intro h
        have hmem : t ∈ T.filter (· < a) := h ▸ mem_filter.mpr ⟨ht, htb⟩
        rw [mem_filter] at hmem
        linarith
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      omega
    have hcomp1 : E c s₁ ∈ K S := (Qb hc hs₁0 hs₁1).mpr hs₁T
    have hcomp2 : E c s₂ ∈ K S := (Qb hc hs₂0 hs₂1).mpr hs₂T
    funext d
    by_contra hne
    have hnz1 : A d.1 (E c s₁) ≠ 0 := (Rr.mp hcomp1).2 d.1 d.2
    have hnz2 : A d.1 (E c s₂) ≠ 0 := (Rr.mp hcomp2).2 d.1 d.2
    have hprod : A d.1 (E c s₁) * A d.1 (E c s₂) < 0 := by
      by_cases h1 : 0 < A d.1 (E c s₁)
      · have h2 : ¬ (0 < A d.1 (E c s₂)) := by
          intro h2; apply hne; simp [J, h1, h2]
        have h2lt : A d.1 (E c s₂) < 0 := lt_of_le_of_ne (not_lt.mp h2) hnz2
        nlinarith
      · have h2 : 0 < A d.1 (E c s₂) := by
          by_contra h2; apply hne; simp [J, h1, h2]
        have h1lt : A d.1 (E c s₁) < 0 := lt_of_le_of_ne (not_lt.mp h1) hnz1
        nlinarith
    set v₁ := A d.1 (E c s₁)
    set v₂ := A d.1 (E c s₂)
    have hdiff_nz : v₁ - v₂ ≠ 0 := by
      intro h0
      have : v₁ = v₂ := sub_eq_zero.mp h0
      rw [this] at hprod
      nlinarith [sq_nonneg v₂]
    set α := v₁ / (v₁ - v₂)
    have hα0 : 0 < α := by
      rcases lt_or_gt_of_ne hnz1 with h1 | h1
      · have h2 : 0 < v₂ := by nlinarith
        exact div_pos_of_neg_of_neg h1 (by linarith)
      · have h2 : v₂ < 0 := by nlinarith
        exact div_pos h1 (by linarith)
    have hα1 : α < 1 := by
      rcases lt_or_gt_of_ne hnz1 with h1 | h1
      · have h2 : 0 < v₂ := by nlinarith
        rw [div_lt_one_of_neg (by linarith)]; linarith
      · have h2 : v₂ < 0 := by nlinarith
        rw [div_lt_one (by linarith)]; linarith
    set t := (1 - α) * s₁ + α * s₂
    have ht0 : 0 < t := by nlinarith
    have ht1 : t < 1 := by nlinarith
    have hray_comb : E c t = (1 - α) • E c s₁ + α • E c s₂ := by
      ext <;> simp [E, t] <;> ring
    have hzero : A d.1 (E c t) = 0 := by
      rw [hray_comb, Ql]
      change (1 - α) * v₁ + α * v₂ = 0
      dsimp only [α]
      field_simp [hdiff_nz]
      ring
    have htT : t ∈ T := by
      by_contra hnotT
      have hcomp := (Qb hc ht0 ht1).mpr hnotT
      exact (Rr.mp hcomp).2 d.1 d.2 hzero
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · exact hno_between hlt hrank t htT ⟨by nlinarith, by nlinarith⟩
    · exact hne rfl
    · exact hno_between hgt hrank.symm t htT ⟨by nlinarith, by nlinarith⟩
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hdiff_of_between (hpts_pos k₁) (hpts_lt k₁) (hpts_pos k₂) (hpts_lt k₂)
        (hpts_notT k₁) (hpts_notT k₂) (by rw [hpts_rank k₁, hpts_rank k₂]; exact hlt) heq
    · exact hdiff_of_between (hpts_pos k₂) (hpts_lt k₂) (hpts_pos k₁) (hpts_lt k₁)
        (hpts_notT k₂) (hpts_notT k₁) (by rw [hpts_rank k₂, hpts_rank k₁]; exact hgt) heq.symm
  have hsplit_eq : Qh S c = univ.image f := by
    ext σ
    simp only [mem_image, mem_univ, true_and]
    constructor
    · intro hσ
      simp only [Qh, mem_filter] at hσ
      obtain ⟨_, s, hs0, hs1, hcomp, hsig⟩ := hσ
      have hsnotT : s ∉ T := (Qb hc hs0 hs1).mp hcomp
      have hle : (T.filter (· < s)).card ≤ T.card := card_filter_le _ _
      let k : Fin (T.card + 1) := ⟨(T.filter (· < s)).card, Nat.lt_succ_of_le hle⟩
      refine ⟨k, ?_⟩
      rw [← hsig]
      exact hsame_of_rank_eq (hpts_pos k) (hpts_lt k) hs0 hs1 (hpts_notT k) hsnotT (hpts_rank k)
    · rintro ⟨k, rfl⟩
      exact hf_mem k
  rw [hsplit_eq, card_image_of_injective _ hf_inj, card_fin, hT_card]

open Classical in
lemma Rf {S : Finset (G C)} {c : G C} (hc : c ∉ S) :
    (L (insert c S)).card = (L S).card + (Qj S c).card + 1 := by
  classical
  let res : (↥(insert c S) → Bool) → (↥S → Bool) :=
    fun τ d => τ ⟨d.1, mem_insert_of_mem d.2⟩
  let extSign : (↥S → Bool) → Bool → (↥(insert c S) → Bool) :=
    fun σ b d => if h : d.1 ∈ S then σ ⟨d.1, h⟩ else b
  have hres_ext : ∀ σ b, res (extSign σ b) = σ := by
    intro σ b; funext d; simp [res, extSign, d.2]
  have hext_self : ∀ σ b, extSign σ b ⟨c, mem_insert_self c S⟩ = b := by
    intro σ b; simp [extSign, hc]
  have hext_res : ∀ τ, extSign (res τ) (τ ⟨c, mem_insert_self c S⟩) = τ := by
    intro τ; funext d
    by_cases h : d.1 ∈ S
    · simp [extSign, res, h]
    · have hdc : d.1 = c := by
        rcases mem_insert.mp d.2 with heq | hmem
        · exact heq
        · exact (h hmem).elim
      have hd_eq : d = ⟨c, mem_insert_self c S⟩ := Subtype.ext hdc
      rw [hd_eq]; simp [extSign, hc]
  have hne_ext : ∀ σ, extSign σ true ≠ extSign σ false := by
    intro σ heq
    have := congrFun heq ⟨c, mem_insert_self c S⟩
    simp [extSign, hc] at this
  have hres_maps : ∀ τ ∈ L (insert c S), res τ ∈ L S := by
    intro τ hτ
    simp only [L, mem_filter, mem_univ, true_and] at hτ ⊢
    obtain ⟨p, hp, hsig⟩ := hτ
    have hpS : p ∈ K S := by
      rw [Rr] at hp ⊢
      exact ⟨hp.1, fun d hd => hp.2 d (mem_insert_of_mem hd)⟩
    refine ⟨p, hpS, ?_⟩
    rw [← hsig]; funext d; rfl
  have hboth_iff : ∀ σ ∈ L S,
      (extSign σ true ∈ L (insert c S) ∧ extSign σ false ∈ L (insert c S)) ↔
        σ ∈ Qh S c := by
    intro σ hσ
    constructor
    · rintro ⟨ht, hf⟩
      simp only [L, mem_filter, mem_univ, true_and] at ht hf
      obtain ⟨p, hp, hsp⟩ := ht
      obtain ⟨q, hq, hsq⟩ := hf
      have hp_pos : 0 < A c p := by
        have h := congrFun hsp ⟨c, mem_insert_self c S⟩
        rw [hext_self] at h
        exact of_decide_eq_true h
      have hq_neg : A c q < 0 := by
        have h := congrFun hsq ⟨c, mem_insert_self c S⟩
        rw [hext_self] at h
        have hle := not_lt.mp (of_decide_eq_false h)
        exact lt_of_le_of_ne hle ((Rr.mp hq).2 c (mem_insert_self c S))
      have hpS : p ∈ K S ∧ J S p = σ := by
        refine ⟨Rr.mpr ⟨(Rr.mp hp).1,
          fun d hd => (Rr.mp hp).2 d (mem_insert_of_mem hd)⟩, ?_⟩
        funext d
        have := congrFun hsp ⟨d.1, mem_insert_of_mem d.2⟩
        simpa [J, extSign, d.2] using this
      have hqS : q ∈ K S ∧ J S q = σ := by
        refine ⟨Rr.mpr ⟨(Rr.mp hq).1,
          fun d hd => (Rr.mp hq).2 d (mem_insert_of_mem hd)⟩, ?_⟩
        funext d
        have := congrFun hsq ⟨d.1, mem_insert_of_mem d.2⟩
        simpa [J, extSign, d.2] using this
      set a := A c p / (A c p - A c q)
      have ha0 : 0 < a := div_pos hp_pos (by linarith)
      have ha1 : a < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      set r := (1 - a) • p + a • q
      have hrS : r ∈ K S ∧ J S r = σ :=
        Qw S σ hpS hqS (by linarith) ha0.le (by ring)
      have hr0 : A c r = 0 := by
        rw [Ql]
        dsimp only [a]
        field_simp [show A c p - A c q ≠ 0 by linarith]
        ring
      obtain ⟨hs0, hs1, hray⟩ := Y (Rr.mp hrS.1).1 hr0
      simp only [Qh, mem_filter]
      exact ⟨hσ, w c r, hs0, hs1, by rw [hray]; exact hrS.1, by rw [hray]; exact hrS.2⟩
    · intro hsplit
      simp only [Qh, mem_filter] at hsplit
      obtain ⟨_, s, hs0, hs1, hrS, hsig⟩ := hsplit
      set r := E c s
      have hr0 : A c r = 0 := (Qe c hs0 hs1).2
      have hopen := Qt S σ
      have hr_mem : r ∈ {p : ℝ × ℝ | p ∈ K S ∧ J S p = σ} := ⟨hrS, hsig⟩
      rw [Metric.isOpen_iff] at hopen
      obtain ⟨δ, hδ, hball⟩ := hopen r hr_mem
      obtain ⟨v, hv⟩ := Rp c
      set M := max |v.1| |v.2| + 1
      have hM : 0 < M := by positivity
      set ε := δ / (2 * M)
      have hε : 0 < ε := div_pos hδ (by positivity)
      have hball_pt : ∀ t : ℝ, |t| ≤ ε → r + t • v ∈ Metric.ball r δ := by
        intro t ht
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have h1 : |(r + t • v).1 - r.1| = |t| * |v.1| := by
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_sub_cancel_left, abs_mul]
        have h2 : |(r + t • v).2 - r.2| = |t| * |v.2| := by
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, add_sub_cancel_left, abs_mul]
        rw [h1, h2]
        have hm1 : |t| * |v.1| ≤ ε * M := by
          have : |v.1| ≤ M := by dsimp only [M]; linarith [le_max_left |v.1| |v.2|]
          nlinarith [abs_nonneg t, abs_nonneg v.1]
        have hm2 : |t| * |v.2| ≤ ε * M := by
          have : |v.2| ≤ M := by dsimp only [M]; linarith [le_max_right |v.1| |v.2|]
          nlinarith [abs_nonneg t, abs_nonneg v.2]
        have hεM : ε * M < δ := by
          dsimp only [ε]; field_simp [hM.ne']; linarith
        exact max_lt (lt_of_le_of_lt hm1 hεM) (lt_of_le_of_lt hm2 hεM)
      have hpos_mem : r + ε • v ∈ {p : ℝ × ℝ | p ∈ K S ∧ J S p = σ} :=
        hball (hball_pt ε (by rw [abs_of_pos hε]))
      have hneg_mem : r + (-ε) • v ∈ {p : ℝ × ℝ | p ∈ K S ∧ J S p = σ} :=
        hball (hball_pt (-ε) (by rw [abs_neg, abs_of_pos hε]))
      constructor
      · simp only [L, mem_filter, mem_univ, true_and]
        refine ⟨r + ε • v, ?_, ?_⟩
        · rw [Rr]
          refine ⟨(Rr.mp hpos_mem.1).1, fun d hd => ?_⟩
          rcases mem_insert.mp hd with rfl | hdS
          · rw [hv, hr0, zero_add]; exact hε.ne'
          · exact (Rr.mp hpos_mem.1).2 d hdS
        · funext d
          by_cases h : d.1 ∈ S
          · simp only [extSign, dif_pos h]
            exact congrFun hpos_mem.2 ⟨d.1, h⟩
          · have hdc : d.1 = c := by
              rcases mem_insert.mp d.2 with heq | hmem
              · exact heq
              · exact (h hmem).elim
            simp only [extSign, dif_neg h, J, hdc, hv, hr0, zero_add, hε, decide_true]
      · simp only [L, mem_filter, mem_univ, true_and]
        refine ⟨r + (-ε) • v, ?_, ?_⟩
        · rw [Rr]
          refine ⟨(Rr.mp hneg_mem.1).1, fun d hd => ?_⟩
          rcases mem_insert.mp hd with rfl | hdS
          · rw [hv, hr0, zero_add]; linarith
          · exact (Rr.mp hneg_mem.1).2 d hdS
        · funext d
          by_cases h : d.1 ∈ S
          · simp only [extSign, dif_pos h]
            exact congrFun hneg_mem.2 ⟨d.1, h⟩
          · have hdc : d.1 = c := by
              rcases mem_insert.mp d.2 with heq | hmem
              · exact heq
              · exact (h hmem).elim
            simp only [extSign, dif_neg h, J, hdc, hv, hr0, zero_add]
            exact decide_eq_false (by linarith)
  have hat_least_one : ∀ σ ∈ L S,
      extSign σ true ∈ L (insert c S) ∨ extSign σ false ∈ L (insert c S) := by
    intro σ hσ
    have hσ' := hσ
    simp only [L, mem_filter, mem_univ, true_and] at hσ'
    obtain ⟨p, hp, hsig⟩ := hσ'
    by_cases h0 : A c p = 0
    · obtain ⟨hs0, hs1, hray⟩ := Y (Rr.mp hp).1 h0
      have hsp : σ ∈ Qh S c := by
        simp only [Qh, mem_filter]
        exact ⟨hσ, w c p, hs0, hs1, by rw [hray]; exact hp, by rw [hray]; exact hsig⟩
      exact Or.inl ((hboth_iff σ hσ).mpr hsp).1
    · have hp_ins : p ∈ K (insert c S) := by
        rw [Rr]
        refine ⟨(Rr.mp hp).1, fun d hd => ?_⟩
        rcases mem_insert.mp hd with rfl | hdS
        · exact h0
        · exact (Rr.mp hp).2 d hdS
      have hsig_ins : J (insert c S) p = extSign σ (decide (0 < A c p)) := by
        funext d
        by_cases h : d.1 ∈ S
        · simp only [extSign, dif_pos h]
          exact congrFun hsig ⟨d.1, h⟩
        · have hdc : d.1 = c := by
            rcases mem_insert.mp d.2 with heq | hmem
            · exact heq
            · exact (h hmem).elim
          simp only [extSign, dif_neg h, J, hdc]
      cases hb : decide (0 < A c p)
      · right; simp only [L, mem_filter, mem_univ, true_and]
        exact ⟨p, hp_ins, by rw [← hb]; exact hsig_ins⟩
      · left; simp only [L, mem_filter, mem_univ, true_and]
        exact ⟨p, hp_ins, by rw [← hb]; exact hsig_ins⟩
  have hfiber_card : ∀ σ ∈ L S,
      ((L (insert c S)).filter (fun τ => res τ = σ)).card =
        1 + if σ ∈ Qh S c then 1 else 0 := by
    intro σ hσ
    have hsub : (L (insert c S)).filter (fun τ => res τ = σ) ⊆
        {extSign σ true, extSign σ false} := by
      intro τ hτ
      rw [mem_filter] at hτ
      have heq := hext_res τ
      rw [hτ.2] at heq
      cases hb : τ ⟨c, mem_insert_self c S⟩ <;>
        (rw [hb] at heq; simp [← heq])
    by_cases hsp : σ ∈ Qh S c
    · rw [if_pos hsp]
      have hboth := (hboth_iff σ hσ).mpr hsp
      have heq : (L (insert c S)).filter (fun τ => res τ = σ) =
          {extSign σ true, extSign σ false} := by
        apply Subset.antisymm hsub
        intro τ hτ
        simp only [mem_insert, mem_singleton] at hτ
        rcases hτ with rfl | rfl
        · exact mem_filter.mpr ⟨hboth.1, hres_ext σ true⟩
        · exact mem_filter.mpr ⟨hboth.2, hres_ext σ false⟩
      rw [heq, card_pair (hne_ext σ)]
    · rw [if_neg hsp, add_zero]
      have hnot_both : ¬ (extSign σ true ∈ L (insert c S) ∧
          extSign σ false ∈ L (insert c S)) := fun h => hsp ((hboth_iff σ hσ).mp h)
      rcases hat_least_one σ hσ with ht | hf
      · have hnf : extSign σ false ∉ L (insert c S) := fun h => hnot_both ⟨ht, h⟩
        have heq : (L (insert c S)).filter (fun τ => res τ = σ) = {extSign σ true} := by
          apply Subset.antisymm
          · intro τ hτ
            have hmem := hsub hτ
            simp only [mem_insert, mem_singleton] at hmem ⊢
            rcases hmem with rfl | rfl
            · rfl
            · exact (hnf (mem_filter.mp hτ).1).elim
          · intro τ hτ
            rw [mem_singleton] at hτ; subst hτ
            exact mem_filter.mpr ⟨ht, hres_ext σ true⟩
        rw [heq, card_singleton]
      · have hnt : extSign σ true ∉ L (insert c S) := fun h => hnot_both ⟨h, hf⟩
        have heq : (L (insert c S)).filter (fun τ => res τ = σ) = {extSign σ false} := by
          apply Subset.antisymm
          · intro τ hτ
            have hmem := hsub hτ
            simp only [mem_insert, mem_singleton] at hmem ⊢
            rcases hmem with rfl | rfl
            · exact (hnt (mem_filter.mp hτ).1).elim
            · rfl
          · intro τ hτ
            rw [mem_singleton] at hτ; subst hτ
            exact mem_filter.mpr ⟨hf, hres_ext σ false⟩
        rw [heq, card_singleton]
  rw [card_eq_sum_card_fiberwise hres_maps]
  rw [sum_congr rfl hfiber_card, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  have hsplit_sub : Qh S c ⊆ L S := filter_subset _ _
  rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hsplit_sub]
  simp only [Nat.cast_id]
  rw [Rn hc]
  omega

/-!
## 5. Exact region formula, double counting, Turan bound, and general position
-/

noncomputable def U (S : Finset (G C)) : Finset (ℝ × ℝ) := by
  classical
  exact ((S ×ˢ S).filter (fun p => p.1.v ≠ p.2.v)).image (fun p => Qi p.1 p.2)

noncomputable def Qk (S : Finset (G C)) (p : ℝ × ℝ) : ℕ := by
  classical
  exact (S.filter (fun c => p ∈ c.Rw)).card

lemma Ru {S : Finset (G C)} {p : ℝ × ℝ} :
    p ∈ U S ↔ p ∈ o ∧ ∃ c₁ ∈ S, ∃ c₂ ∈ S, c₁ ≠ c₂ ∧ p ∈ c₁.Rw ∧ p ∈ c₂.Rw := by
  classical
  simp only [U, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨c₁, c₂, ⟨⟨hc1, hc2⟩, hdv⟩, rfl⟩
    obtain ⟨ht, h1, h2⟩ := Rd hdv
    exact ⟨ht, c₁, hc1, c₂, hc2, fun h => hdv (congrArg G.v h), h1, h2⟩
  · rintro ⟨ht, c₁, hc1, c₂, hc2, hne, h1, h2⟩
    have hdv : c₁.v ≠ c₂.v := fun hv => Qf hv hne ht ⟨h1, h2⟩
    exact ⟨c₁, c₂, ⟨⟨hc1, hc2⟩, hdv⟩, (Qg hdv ht h1 h2).symm⟩

lemma Qv {S : Finset (G C)} {p : ℝ × ℝ}
    (hp : p ∈ U S) : 2 ≤ Qk S p := by
  classical
  obtain ⟨_, c₁, hc1, c₂, hc2, hne, h1, h2⟩ := Ru.mp hp
  have hsub : ({c₁, c₂} : Finset (G C)) ⊆ S.filter (fun c => p ∈ c.Rw) := by
    intro c hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact mem_filter.mpr ⟨hc1, h1⟩
    · exact mem_filter.mpr ⟨hc2, h2⟩
  have := card_le_card hsub
  rwa [card_pair hne] at this

lemma Re (S : Finset (G C)) :
    (L S).card = 1 + S.card + ∑ p ∈ U S, (Qk S p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hempty : U ∅ = ∅ := by simp [U]
    rw [hempty, sum_empty, card_empty]
    have hreal : L ∅ = univ := by
      ext σ
      simp only [L, mem_filter, mem_univ, true_and, iff_true]
      refine ⟨(1 / 4, 1 / 4), ?_, funext fun x => notMem_empty x.1 x.2 |>.elim⟩
      rw [Rr]
      exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, fun c hc => (notMem_empty c hc).elim⟩
    rw [hreal, card_univ]
    simp
  | @insert c S hc ih =>
    rw [Rf hc, ih, card_insert_of_notMem hc]
    have hsub_cross : U S ⊆ U (insert c S) := by
      intro p hp
      obtain ⟨ht, c₁, hc1, c₂, hc2, hne, h1, h2⟩ := Ru.mp hp
      exact Ru.mpr
        ⟨ht, c₁, mem_insert_of_mem hc1, c₂, mem_insert_of_mem hc2, hne, h1, h2⟩
    have hsub_inter : Qj S c ⊆ U (insert c S) := by
      intro p hp
      obtain ⟨ht, hcp, d, hdS, hdp⟩ := (Z hc).mp hp
      exact Ru.mpr
        ⟨ht, c, mem_insert_self c S, d, mem_insert_of_mem hdS,
          fun heq => hc (heq ▸ hdS), hcp, hdp⟩
    have hpt : ∀ p ∈ U (insert c S),
        Qk (insert c S) p - 1 =
          (Qk S p - 1) + if p ∈ Qj S c then 1 else 0 := by
      intro p hp
      by_cases hpi : p ∈ Qj S c
      · rw [if_pos hpi]
        obtain ⟨ht, hcp, d, hdS, hdp⟩ := (Z hc).mp hpi
        have hmult_ins : Qk (insert c S) p = Qk S p + 1 := by
          unfold Qk
          rw [filter_insert, if_pos hcp, card_insert_of_notMem]
          intro hmem; exact hc (mem_filter.mp hmem).1
        have hmult_pos : 1 ≤ Qk S p := card_pos.mpr ⟨d, mem_filter.mpr ⟨hdS, hdp⟩⟩
        omega
      · rw [if_neg hpi, add_zero]
        have hnotc : p ∉ c.Rw := by
          intro hcp
          obtain ⟨ht, c₁, hc1, c₂, hc2, hne, h1, h2⟩ := Ru.mp hp
          rcases mem_insert.mp hc1 with rfl | hc1S
          · rcases mem_insert.mp hc2 with rfl | hc2S
            · exact hne rfl
            · exact hpi ((Z hc).mpr ⟨ht, hcp, c₂, hc2S, h2⟩)
          · exact hpi ((Z hc).mpr ⟨ht, hcp, c₁, hc1S, h1⟩)
        have hmult_eq : Qk (insert c S) p = Qk S p := by
          unfold Qk
          rw [filter_insert, if_neg hnotc]
        rw [hmult_eq]
    have hzero_new : ∀ p ∈ U (insert c S), p ∉ U S → Qk S p - 1 = 0 := by
      intro p hp hnot
      have hle : Qk S p ≤ 1 := by
        by_contra hgt
        push_neg at hgt
        obtain ⟨c₁, hc1, c₂, hc2, hne⟩ := one_lt_card.mp hgt
        rw [mem_filter] at hc1 hc2
        have ht := (Ru.mp hp).1
        exact hnot (Ru.mpr ⟨ht, c₁, hc1.1, c₂, hc2.1, hne, hc1.2, hc2.2⟩)
      omega
    have hsum_eq :
        ∑ p ∈ U (insert c S), (Qk (insert c S) p - 1) =
          (∑ p ∈ U S, (Qk S p - 1)) + (Qj S c).card := by
      rw [sum_congr rfl hpt, sum_add_distrib]
      congr 1
      · exact (sum_subset hsub_cross hzero_new).symm
      · rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hsub_inter]
        simp
    omega

lemma Rj (S : Finset (G C)) :
    ∑ p ∈ U S, Qk S p * (Qk S p - 1) =
      2 * ((S.filter (·.v = 0)).card * (S.filter (·.v = 1)).card +
           (S.filter (·.v = 1)).card * (S.filter (·.v = 2)).card +
           (S.filter (·.v = 2)).card * (S.filter (·.v = 0)).card) := by
  classical
  set P := (S ×ˢ S).filter (fun q => q.1.v ≠ q.2.v)
  have hmaps : ∀ q ∈ P, Qi q.1 q.2 ∈ U S := fun q hq =>
    mem_image_of_mem _ hq
  have hP_card : P.card =
      ∑ p ∈ U S, (P.filter (fun q => Qi q.1 q.2 = p)).card :=
    card_eq_sum_card_fiberwise hmaps
  have hfiber : ∀ p ∈ U S,
      (P.filter (fun q => Qi q.1 q.2 = p)).card = Qk S p * (Qk S p - 1) := by
    intro p hp
    have ht := (Ru.mp hp).1
    set Sp := S.filter (fun c => p ∈ c.Rw)
    have heq : P.filter (fun q => Qi q.1 q.2 = p) = (Sp ×ˢ Sp).filter (fun q => q.1 ≠ q.2) := by
      ext ⟨c₁, c₂⟩
      simp only [P, Sp, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨hc1, hc2⟩, hdv⟩, hint⟩
        obtain ⟨_, h1, h2⟩ := Rd hdv
        rw [hint] at h1 h2
        exact ⟨⟨⟨hc1, h1⟩, ⟨hc2, h2⟩⟩, fun h => hdv (congrArg G.v h)⟩
      · rintro ⟨⟨⟨hc1, h1⟩, ⟨hc2, h2⟩⟩, hne⟩
        have hdv : c₁.v ≠ c₂.v := fun hv => Qf hv hne ht ⟨h1, h2⟩
        exact ⟨⟨⟨hc1, hc2⟩, hdv⟩, (Qg hdv ht h1 h2).symm⟩
    rw [heq]
    have hdiag : ((Sp ×ˢ Sp).filter (fun q => q.1 = q.2)).card = Sp.card := by
      have heq_diag : (Sp ×ˢ Sp).filter (fun q => q.1 = q.2) = Sp.image (fun c => (c, c)) := by
        ext ⟨a, b⟩
        simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
        · rintro ⟨c, hc, rfl, rfl⟩; exact ⟨⟨hc, hc⟩, rfl⟩
      rw [heq_diag, card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
    have hsplit := card_filter_add_card_filter_not (s := Sp ×ˢ Sp) (p := fun q => q.1 = q.2)
    rw [card_product, hdiag] at hsplit
    have hmul : Sp.card * Sp.card = Sp.card + Sp.card * (Sp.card - 1) := by
      cases h : Sp.card with
      | zero => simp
      | succ k => simp [Nat.mul_succ]; ring
    change ((Sp ×ˢ Sp).filter (fun q => ¬ q.1 = q.2)).card = Sp.card * (Sp.card - 1)
    omega
  rw [← sum_congr rfl hfiber, ← hP_card]
  -- Count P directly by vertex pairs
  set S0 := S.filter (·.v = 0)
  set S1 := S.filter (·.v = 1)
  set S2 := S.filter (·.v = 2)
  have hpart : S = S0 ∪ (S1 ∪ S2) := by
    ext c
    simp only [S0, S1, S2, mem_union, mem_filter]
    constructor
    · intro hc
      have hv : c.v = 0 ∨ c.v = 1 ∨ c.v = 2 := Qd c.v
      rcases hv with h | h | h
      · exact Or.inl ⟨hc, h⟩
      · exact Or.inr (Or.inl ⟨hc, h⟩)
      · exact Or.inr (Or.inr ⟨hc, h⟩)
    · rintro (⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
  have hsame : ((S ×ˢ S).filter (fun q => q.1.v = q.2.v)).card =
      S0.card * S0.card + S1.card * S1.card + S2.card * S2.card := by
    have heq : (S ×ˢ S).filter (fun q => q.1.v = q.2.v) =
        (S0 ×ˢ S0) ∪ ((S1 ×ˢ S1) ∪ (S2 ×ˢ S2)) := by
      ext ⟨a, b⟩
      simp only [S0, S1, S2, mem_filter, mem_product, mem_union]
      constructor
      · rintro ⟨⟨ha, hb⟩, hv⟩
        have h : a.v = 0 ∨ a.v = 1 ∨ a.v = 2 := Qd a.v
        rcases h with h | h | h
        · exact Or.inl ⟨⟨ha, h⟩, ⟨hb, hv.symm.trans h⟩⟩
        · exact Or.inr (Or.inl ⟨⟨ha, h⟩, ⟨hb, hv.symm.trans h⟩⟩)
        · exact Or.inr (Or.inr ⟨⟨ha, h⟩, ⟨hb, hv.symm.trans h⟩⟩)
      · rintro (⟨⟨ha, h1⟩, ⟨hb, h2⟩⟩ | ⟨⟨ha, h1⟩, ⟨hb, h2⟩⟩ | ⟨⟨ha, h1⟩, ⟨hb, h2⟩⟩) <;>
          exact ⟨⟨ha, hb⟩, h1.trans h2.symm⟩
    rw [heq]
    have hd12 : Disjoint (S1 ×ˢ S1) (S2 ×ˢ S2) := by
      rw [disjoint_left]; rintro ⟨a, b⟩ h1 h2
      simp only [S1, S2, mem_product, mem_filter] at h1 h2
      exact absurd (h1.1.2.symm.trans h2.1.2) (by decide)
    have hd0 : Disjoint (S0 ×ˢ S0) ((S1 ×ˢ S1) ∪ (S2 ×ˢ S2)) := by
      rw [disjoint_left]; rintro ⟨a, b⟩ h0 h12
      simp only [S0, S1, S2, mem_union, mem_product, mem_filter] at h0 h12
      rcases h12 with h1 | h2
      · exact absurd (h0.1.2.symm.trans h1.1.2) (by decide)
      · exact absurd (h0.1.2.symm.trans h2.1.2) (by decide)
    rw [card_union_of_disjoint hd0, card_union_of_disjoint hd12,
      card_product, card_product, card_product]
    omega
  have hS_card : S.card = S0.card + S1.card + S2.card := by
    have hd12 : Disjoint S1 S2 := by
      rw [disjoint_left]; intro a h1 h2
      simp only [S1, S2, mem_filter] at h1 h2
      exact absurd (h1.2.symm.trans h2.2) (by decide)
    have hd0 : Disjoint S0 (S1 ∪ S2) := by
      rw [disjoint_left]; intro a h0 h12
      simp only [S0, S1, S2, mem_union, mem_filter] at h0 h12
      rcases h12 with h1 | h2
      · exact absurd (h0.2.symm.trans h1.2) (by decide)
      · exact absurd (h0.2.symm.trans h2.2) (by decide)
    conv_lhs => rw [hpart]
    rw [card_union_of_disjoint hd0, card_union_of_disjoint hd12]
    omega
  have hsplit := card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun q => q.1.v = q.2.v)
  rw [card_product, hsame, hS_card] at hsplit
  change ((S ×ˢ S).filter (fun q => ¬ q.1.v = q.2.v)).card = _
  nlinarith
lemma Rs (n : ℕ) :
    (n / 3) + ((n + 1) / 3) + ((n + 2) / 3) = n ∧
      (n / 3) * ((n + 1) / 3) + ((n + 1) / 3) * ((n + 2) / 3) + ((n + 2) / 3) * (n / 3) = n ^ 2 / 3 := by
  obtain ⟨q, rfl | rfl | rfl⟩ : ∃ q, n = 3 * q ∨ n = 3 * q + 1 ∨ n = 3 * q + 2 :=
    ⟨n / 3, by omega⟩
  · have h1 : 3 * q / 3 = q := by omega
    have h2 : (3 * q + 1) / 3 = q := by omega
    have h3 : (3 * q + 2) / 3 = q := by omega
    have hsq : (3 * q) ^ 2 / 3 = 3 * q ^ 2 := by
      have : (3 * q) ^ 2 = 3 * (3 * q ^ 2) := by ring
      rw [this, Nat.mul_div_right _ (by norm_num)]
    rw [h1, h2, h3, hsq]
    constructor <;> ring
  · have h1 : (3 * q + 1) / 3 = q := by omega
    have h2 : (3 * q + 1 + 1) / 3 = q := by omega
    have h3 : (3 * q + 1 + 2) / 3 = q + 1 := by omega
    have hsq : (3 * q + 1) ^ 2 / 3 = 3 * q ^ 2 + 2 * q := by
      have : (3 * q + 1) ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by ring
      rw [this]; omega
    rw [h1, h2, h3, hsq]
    constructor <;> ring
  · have h1 : (3 * q + 2) / 3 = q := by omega
    have h2 : (3 * q + 2 + 1) / 3 = q + 1 := by omega
    have h3 : (3 * q + 2 + 2) / 3 = q + 1 := by omega
    have hsq : (3 * q + 2) ^ 2 / 3 = 3 * q ^ 2 + 4 * q + 1 := by
      have : (3 * q + 2) ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by ring
      rw [this]; omega
    rw [h1, h2, h3, hsq]
    constructor <;> ring

lemma Qm (F : Finset ℝ) (k : ℕ) :
    ∃ f : Fin k → ℝ, Function.Injective f ∧ ∀ i, 0 < f i ∧ f i < 1 ∧ f i ∉ F := by
  classical
  induction k with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨f, hfinj, hfspec⟩ := ih
    let B : Finset ℝ := F ∪ univ.image f
    have hinf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
    obtain ⟨x, hxIoo, hxnotB⟩ := (hinf.diff (finite_toSet B)).nonempty
    simp only [Set.mem_Ioo, mem_coe, B, mem_union, mem_image,
      mem_univ, true_and, not_or, not_exists] at hxIoo hxnotB
    let g : Fin (k + 1) → ℝ := Fin.snoc f x
    refine ⟨g, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
        simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at h
        exact (hxnotB.2 j' h.symm).elim
      · refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
        · simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at h
          exact (hxnotB.2 i' h).elim
        · simp only [g, Fin.snoc_castSucc] at h
          exact congrArg Fin.castSucc (hfinj h)
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [g, Fin.snoc_last]
        exact ⟨hxIoo.1, hxIoo.2, hxnotB.1⟩
      · simp only [g, Fin.snoc_castSucc]
        exact hfspec i'

lemma Ra (n : ℕ) :
    ∃ c : Fin n → G C, Function.Injective c ∧
      Qx c = ((1 + n + n ^ 2 / 3 : ℕ) : ℕ∞) := by
  classical
  set n0 := n / 3
  set n1 := (n + 1) / 3
  set n2 := (n + 2) / 3
  obtain ⟨hsum, hturan⟩ := Rs n
  obtain ⟨f0, hf0_inj, hf0_spec⟩ := Qm ∅ n0
  obtain ⟨f1, hf1_inj, hf1_spec⟩ := Qm ∅ n1
  let c0 : Fin n0 → G C := fun i => W 0 (f0 i) (hf0_spec i).1 (hf0_spec i).2.1
  let c1 : Fin n1 → G C := fun j => W 1 (f1 j) (hf1_spec j).1 (hf1_spec j).2.1
  let F : Finset ℝ :=
    (univ : Finset (Fin n0 × Fin n1)).image
      (fun ij => let p := Qi (c0 ij.1) (c1 ij.2); p.1 / (1 - p.2))
  obtain ⟨f2, hf2_inj, hf2_spec⟩ := Qm F n2
  let c2 : Fin n2 → G C := fun k => W 2 (f2 k) (hf2_spec k).1 (hf2_spec k).2.1
  let eSum : Fin n0 ⊕ Fin n1 ⊕ Fin n2 ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  let g : Fin n0 ⊕ Fin n1 ⊕ Fin n2 → G C
    | Sum.inl i => c0 i
    | Sum.inr (Sum.inl j) => c1 j
    | Sum.inr (Sum.inr k) => c2 k
  have hg_inj : Function.Injective g := by
    intro a b hab
    rcases a with i | (j | k) <;> rcases b with i' | (j' | k')
    · have hp := congrArg X hab
      simp only [g, c0, Qa] at hp
      exact congrArg Sum.inl (hf0_inj hp)
    · have hv := congrArg G.v hab; simp [g, c0, c1, W] at hv
    · have hv := congrArg G.v hab; simp [g, c0, c2, W] at hv
    · have hv := congrArg G.v hab; simp [g, c0, c1, W] at hv
    · have hp := congrArg X hab
      simp only [g, c1, Qa] at hp
      exact congrArg (Sum.inr ∘ Sum.inl) (hf1_inj hp)
    · have hv := congrArg G.v hab; simp [g, c1, c2, W] at hv
    · have hv := congrArg G.v hab; simp [g, c0, c2, W] at hv
    · have hv := congrArg G.v hab; simp [g, c1, c2, W] at hv
    · have hp := congrArg X hab
      simp only [g, c2, Qa] at hp
      exact congrArg (Sum.inr ∘ Sum.inr) (hf2_inj hp)
  let c : Fin n → G C := g ∘ eSum.symm
  have hc_inj : Function.Injective c := hg_inj.comp eSum.symm.injective
  let S : Finset (G C) := univ.image c
  have hS_card : S.card = n := by
    rw [card_image_of_injective _ hc_inj, card_fin]
  have hS_img : S = univ.image g := by
    ext x
    simp only [S, mem_image, mem_univ, true_and, c, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨eSum.symm i, hi⟩, fun ⟨a, ha⟩ => ⟨eSum a, by simpa using ha⟩⟩
  have hS0 : (S.filter (·.v = 0)).card = n0 := by
    have heq : S.filter (·.v = 0) = univ.image c0 := by
      ext x
      rw [hS_img]
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, rfl⟩, hv⟩
        rcases a with i | (j | k)
        · exact ⟨i, rfl⟩
        · simp [g, c1, W] at hv
        · simp [g, c2, W] at hv
      · rintro ⟨i, rfl⟩
        exact ⟨⟨Sum.inl i, rfl⟩, rfl⟩
    rw [heq, card_image_of_injective _ (fun i j h => by
      have hp := congrArg X h; simp only [c0, Qa] at hp; exact hf0_inj hp),
      card_fin]
  have hS1 : (S.filter (·.v = 1)).card = n1 := by
    have heq : S.filter (·.v = 1) = univ.image c1 := by
      ext x
      rw [hS_img]
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, rfl⟩, hv⟩
        rcases a with i | (j | k)
        · simp [g, c0, W] at hv
        · exact ⟨j, rfl⟩
        · simp [g, c2, W] at hv
      · rintro ⟨j, rfl⟩
        exact ⟨⟨Sum.inr (Sum.inl j), rfl⟩, rfl⟩
    rw [heq, card_image_of_injective _ (fun i j h => by
      have hp := congrArg X h; simp only [c1, Qa] at hp; exact hf1_inj hp),
      card_fin]
  have hS2 : (S.filter (·.v = 2)).card = n2 := by
    have heq : S.filter (·.v = 2) = univ.image c2 := by
      ext x
      rw [hS_img]
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, rfl⟩, hv⟩
        rcases a with i | (j | k)
        · simp [g, c0, W] at hv
        · simp [g, c1, W] at hv
        · exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨⟨Sum.inr (Sum.inr k), rfl⟩, rfl⟩
    rw [heq, card_image_of_injective _ (fun i j h => by
      have hp := congrArg X h; simp only [c2, Qa] at hp; exact hf2_inj hp),
      card_fin]
  have hmult2 : ∀ p ∈ U S, Qk S p = 2 := by
    intro p hp
    have hge := Qv hp
    have hle : Qk S p ≤ 2 := by
      by_contra hgt
      push_neg at hgt
      have ht := (Ru.mp hp).1
      set Sp := S.filter (fun x => p ∈ x.Rw)
      have hv_inj : Set.InjOn G.v (Sp : Set (G C)) := by
        intro x hx y hy hxy
        by_contra hne
        exact Qf hxy hne ht
          ⟨(mem_filter.mp hx).2, (mem_filter.mp hy).2⟩
      have hcard_img : (Sp.image G.v).card = Sp.card :=
        card_image_of_injOn hv_inj
      have hsub_univ : Sp.image G.v ⊆ univ := subset_univ _
      have heq_univ : Sp.image G.v = univ := by
        apply eq_of_subset_of_card_le hsub_univ
        rw [card_fin, hcard_img]
        exact hgt
      have hmem0 : (0 : Fin 3) ∈ Sp.image G.v := heq_univ ▸ mem_univ _
      have hmem1 : (1 : Fin 3) ∈ Sp.image G.v := heq_univ ▸ mem_univ _
      have hmem2 : (2 : Fin 3) ∈ Sp.image G.v := heq_univ ▸ mem_univ _
      obtain ⟨x0, hx0, hv0⟩ := mem_image.mp hmem0
      obtain ⟨x1, hx1, hv1⟩ := mem_image.mp hmem1
      obtain ⟨x2, hx2, hv2⟩ := mem_image.mp hmem2
      rw [mem_filter, hS_img, mem_image] at hx0 hx1 hx2
      obtain ⟨⟨a0, _, rfl⟩, hp0⟩ := hx0
      obtain ⟨⟨a1, _, rfl⟩, hp1⟩ := hx1
      obtain ⟨⟨a2, _, rfl⟩, hp2⟩ := hx2
      obtain ⟨i, rfl⟩ : ∃ i, a0 = Sum.inl i := by
        rcases a0 with i | (j | k)
        · exact ⟨i, rfl⟩
        · simp [g, c1, W] at hv0
        · simp [g, c2, W] at hv0
      obtain ⟨j, rfl⟩ : ∃ j, a1 = Sum.inr (Sum.inl j) := by
        rcases a1 with i' | (j | k)
        · simp [g, c0, W] at hv1
        · exact ⟨j, rfl⟩
        · simp [g, c2, W] at hv1
      obtain ⟨k, rfl⟩ : ∃ k, a2 = Sum.inr (Sum.inr k) := by
        rcases a2 with i' | (j' | k)
        · simp [g, c0, W] at hv2
        · simp [g, c1, W] at hv2
        · exact ⟨k, rfl⟩
      have hp_eq : p = Qi (c0 i) (c1 j) :=
        Qg (show (0 : Fin 3) ≠ 1 by decide) ht hp0 hp1
      have hfunc2 := (Qo ht).mp hp2
      change A (c2 k) p = 0 at hfunc2
      rw [A] at hfunc2
      have hv2' : (c2 k).v = 2 := rfl
      rw [hv2', Qa] at hfunc2
      have h1py : 1 - p.2 ≠ 0 := by rcases ht with ⟨h1, h2, h3⟩; linarith
      have hf2_eq : f2 k = p.1 / (1 - p.2) := by
        rw [eq_div_iff h1py]; linarith
      have hf2_memF : f2 k ∈ F := by
        rw [hf2_eq, hp_eq]
        exact mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩
      exact (hf2_spec k).2.2 hf2_memF
    omega
  have hsum_mult : ∑ p ∈ U S, (Qk S p - 1) = n ^ 2 / 3 := by
    have hdc := Rj S
    rw [hS0, hS1, hS2, hturan] at hdc
    have h2 : ∑ p ∈ U S, Qk S p * (Qk S p - 1) =
        2 * ∑ p ∈ U S, (Qk S p - 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [hmult2 p hp]
    omega
  have hreal : (L S).card = 1 + n + n ^ 2 / 3 := by
    rw [Re S, hS_card, hsum_mult]
  refine ⟨c, hc_inj, ?_⟩
  unfold Qx
  have hset : o \ ⋃ i, (c i).Rw = K S := by
    rw [K]
    congr 1
    ext p
    simp only [Set.mem_iUnion, S, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨c i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨i, hi⟩⟩
  rw [hset, Qz S, hreal]
open OMA.S_oeis_a007980

lemma Rc {p : ℝ × ℝ} (hp : p ∈ o) (c : G C) :
    p ∈ cevianSet c.v (X c) ↔ p ∈ c.Rw := by
  have hv (v : Fin 3) : C v = vertex v := by fin_cases v <;> rfl
  have he : c.e = oppositePoint c.v (X c) := by
    have h := (l c).2.2
    rcases Qd c.v with ht | ht | ht <;> rw [ht] at h ⊢ <;> exact h
  have ray (s : ℝ) : E c s =
      ((1 - s) * (vertex c.v).1 + s * (oppositePoint c.v (X c)).1,
        (1 - s) * (vertex c.v).2 + s * (oppositePoint c.v (X c)).2) := by
    rw [E, hv, he] <;> rfl
  rw [Qo hp]
  constructor
  · rintro ⟨s, hs0, hs1, heq⟩
    have hz := (Qe c hs0 hs1).2
    rwa [ray s, ← heq] at hz
  · intro hz
    obtain ⟨hs0, hs1, hs⟩ := Y hp hz
    exact ⟨w c p, hs0, hs1, hs.symm.trans (ray _)⟩

noncomputable def Rg {n : ℕ} (d : Fin n → Fin 3 × ℝ) : ℕ :=
  Nat.card (ConnectedComponents ↥(openTriangle \ ⋃ i, cevianSet (d i).1 (d i).2))

lemma Rl {n : ℕ} (c : Fin n → G C) :
    Rg (fun i => ((c i).v, X (c i))) = (Qx c).toNat := by
  have hset : openTriangle \ ⋃ i, cevianSet (c i).v (X (c i)) =
      o \ ⋃ i, (c i).Rw := by
    ext p
    simp only [Set.mem_diff, Set.mem_iUnion, not_exists]
    constructor
    · rintro ⟨hp, hn⟩
      exact ⟨hp, fun i hi => hn i ((Rc hp (c i)).mpr hi)⟩
    · rintro ⟨hp, hn⟩
      exact ⟨hp, fun i hi => hn i ((Rc hp (c i)).mp hi)⟩
  unfold Rg Qx
  change Nat.card (ConnectedComponents ↥(openTriangle \ ⋃ i, cevianSet (c i).v (X (c i)))) = _
  rw [hset] <;> rfl
def N (n : ℕ) : ℤ := ((1 + n + n ^ 2 / 3 : ℕ) : ℤ)

lemma H (q r : ℕ) : N (3*q+r) =
    1 + 3*(q : ℤ) + (r : ℤ) + 3*(q : ℤ)^2 + 2*(q : ℤ)*r + ((r^2/3 : ℕ) : ℤ) := by
  have hdiv : (3*q+r)^2 / 3 = 3*q^2 + 2*q*r + r^2/3 := by
    have hh : (3*q+r)^2 = r^2 + (3*q^2 + 2*q*r)*3 := by ring
    rw [hh]
    omega
  unfold N
  rw [hdiv]
  push_cast <;> ring

lemma Ro (n : ℕ) : N (n+5) =
    2 * N (n+4) - N (n+3) + N (n+2) -
      2 * N (n+1) + N n := by
  obtain ⟨q, h | h | h⟩ : ∃ q, n = 3*q ∨ n = 3*q+1 ∨ n = 3*q+2 := ⟨n/3, by omega⟩
  · subst n
    change N (3*q+5) = 2 * N (3*q+4) - N (3*q+3) + N (3*q+2) - 2 * N (3*q+1) + N (3*q+0)
    rw [H q 0, H q 1, H q 2, H q 3, H q 4, H q 5]
    norm_num <;> ring
  · subst n
    change N (3*q+6) = 2 * N (3*q+5) - N (3*q+4) + N (3*q+3) - 2 * N (3*q+2) + N (3*q+1)
    rw [H q 1, H q 2, H q 3, H q 4, H q 5, H q 6]
    norm_num <;> ring
  · subst n
    change N (3*q+7) = 2 * N (3*q+6) - N (3*q+5) + N (3*q+4) - 2 * N (3*q+3) + N (3*q+2)
    rw [H q 2, H q 3, H q 4, H q 5, H q 6, H q 7]
    norm_num <;> ring

lemma Qp : ∀ n : ℕ, a n = N n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | n + 5 => by
      rw [a, Qp (n+4), Qp (n+3), Qp (n+2),
        Qp (n+1), Qp n]
      exact (Ro n).symm

end OMA.Gx

open OMA.Gx OMA.S_oeis_a007980 in
theorem OMA.solution : OMA.R_oeis_a007980_R1.H1 := by
  classical
  intro n
  rw [Qp, N, Int.toNat_natCast]
  obtain ⟨c, -, hc⟩ := Ra n
  refine ⟨fun i => ((c i).v, X (c i)), fun i =>
    ⟨(l (c i)).1, (l (c i)).2.1⟩, ?_⟩
  show _ = Rg fun i => ((c i).v, X (c i))
  simp only [Rl, hc, ENat.toNat_natCast]
