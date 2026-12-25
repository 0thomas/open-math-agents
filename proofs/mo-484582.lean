import OMAStatements.S_mo_484582
import Mathlib

namespace OMA_H_S
open OMA.S_mo_484582

def lf {m m' : ℕ} (f : Fin m → Fin m') : Fin (m+1) → Fin (m'+1) :=
  Fin.cons 0 (Fin.succ ∘ f)

lemma cons_lf {α : Type} {m m' : ℕ} (f : Fin m → Fin m') (a : α) (ρ : Fin m' → α) :
    (Fin.cons a ρ : Fin (m'+1) → α) ∘ lf f = Fin.cons a (ρ ∘ f) := by
  funext i
  refine Fin.cases ?_ ?_ i <;> simp [lf]

def rt {m m' : ℕ} (f : Fin m → Fin m') : NatTerm m → NatTerm m'
  | .var i => .var (f i)
  | .zero => .zero
  | .succ t => .succ (rt f t)
  | .add a b => .add (rt f a) (rt f b)
  | .mul a b => .mul (rt f a) (rt f b)

lemma rt_eval {m m' : ℕ} (f : Fin m → Fin m') (ρ : Fin m' → ℕ) (t : NatTerm m) :
    (rt f t).eval ρ = t.eval (ρ ∘ f) := by
  induction t <;> simp_all [rt, NatTerm.eval]

def rn : ∀ {m k m' k' : ℕ}, (Fin m → Fin m') → (Fin k → Fin k') → L2Formula m k → L2Formula m' k'
  | _, _, _, _, f, _, .eq a b => .eq (rt f a) (rt f b)
  | _, _, _, _, f, g, .memSet t j => .memSet (rt f t) (g j)
  | _, _, _, _, f, _, .memOracle t => .memOracle (rt f t)
  | _, _, _, _, f, g, .not φ => .not (rn f g φ)
  | _, _, _, _, f, g, .and φ ψ => .and (rn f g φ) (rn f g ψ)
  | _, _, _, _, f, g, .exNat φ => .exNat (rn (lf f) g φ)
  | _, _, _, _, f, g, .exSet φ => .exSet (rn f (lf g) φ)

lemma rn_eval (S : Set (Set ℕ)) (X : Set ℕ) {m k : ℕ} (φ : L2Formula m k) :
    ∀ {m' k' : ℕ} (f : Fin m → Fin m') (g : Fin k → Fin k') (ρ : Fin m' → ℕ) (σ : Fin k' → Set ℕ),
      (rn f g φ).eval S X ρ σ ↔ φ.eval S X (ρ ∘ f) (σ ∘ g) := by
  induction φ with
  | eq a b => intros; simp only [rn, L2Formula.eval, rt_eval]
  | memSet t j => intros; simp only [rn, L2Formula.eval, rt_eval, Function.comp]
  | memOracle t => intros; simp only [rn, L2Formula.eval, rt_eval]
  | not φ ih => intros; simp only [rn, L2Formula.eval, ih]
  | and φ ψ ih1 ih2 => intros; simp only [rn, L2Formula.eval, ih1, ih2]
  | exNat φ ih => intros; simp only [rn, L2Formula.eval, ih, cons_lf]
  | exSet φ ih => intros; simp only [rn, L2Formula.eval, ih, cons_lf]

def toFO : ∀ {m k : ℕ}, L2Formula m k → SetFO m k
  | _, _, .eq a b => .eqNat a b
  | _, _, .memSet t j => .memNat t j
  | _, _, .memOracle t => .memOracle t
  | _, _, .not φ => .not (toFO φ)
  | _, _, .and φ ψ => .and (toFO φ) (toFO ψ)
  | _, _, .exNat φ => .exNat (toFO φ)
  | _, _, .exSet φ => .exSet (toFO φ)

lemma toFO_eval {U : Type} (D : Set U) (mn : ℕ → U → Prop) (ms : U → U → Prop) (X : Set ℕ)
    {m k : ℕ} (φ : L2Formula m k) :
    ∀ (ρ : Fin m → ℕ) (σ : Fin k → Set ℕ) (u : Fin k → U),
      (∀ j, u j ∈ D ∧ ∀ n, n ∈ σ j ↔ mn n (u j)) →
      (φ.eval (realsOf mn D) X ρ σ ↔ (toFO φ).eval D mn ms X ρ u) := by
  induction φ with
  | eq a b => intros; simp only [toFO, L2Formula.eval, SetFO.eval]
  | memSet t j => intro ρ σ u h; simp only [toFO, L2Formula.eval, SetFO.eval]; exact (h j).2 _
  | memOracle t => intros; simp only [toFO, L2Formula.eval, SetFO.eval]
  | not φ ih => intro ρ σ u h; simp only [toFO, L2Formula.eval, SetFO.eval, ih ρ σ u h]
  | and φ ψ ih1 ih2 =>
      intro ρ σ u h; simp only [toFO, L2Formula.eval, SetFO.eval, ih1 ρ σ u h, ih2 ρ σ u h]
  | exNat φ ih =>
      intro ρ σ u h; simp only [toFO, L2Formula.eval, SetFO.eval]
      exact exists_congr (fun n => ih _ σ u h)
  | exSet φ ih =>
      intro ρ σ u h; simp only [toFO, L2Formula.eval, SetFO.eval]
      have ext : ∀ (A : Set ℕ) (v : U), v ∈ D → (∀ n, n ∈ A ↔ mn n v) →
          ∀ j, (Fin.cons v u : Fin _ → U) j ∈ D ∧
            ∀ n, n ∈ (Fin.cons A σ : Fin _ → Set ℕ) j ↔ mn n ((Fin.cons v u : Fin _ → U) j) := by
        intro A v hv hA j
        refine Fin.cases ?_ ?_ j
        · simpa using ⟨hv, hA⟩
        · intro i; simpa using h i
      constructor
      · rintro ⟨A, ⟨v, hv, hA⟩, he⟩
        exact ⟨v, hv, (ih _ _ _ (ext A v hv hA)).1 he⟩
      · rintro ⟨v, hv, he⟩
        exact ⟨{n | mn n v}, ⟨v, hv, fun _ => Iff.rfl⟩,
          (ih _ _ _ (ext _ v hv (fun _ => Iff.rfl))).2 he⟩

variable {U : Type} {D : Set U} {mn : ℕ → U → Prop} {ms : U → U → Prop} {X : Set ℕ}

def tr (C : RealCoding D mn ms X) : ∀ {m k : ℕ}, SetFO m k → L2Formula m k
  | _, _, .eqNat a b => .eq a b
  | _, _, .memOracle t => .memOracle t
  | _, _, .memNat t j =>
      .exNat (.and (.eq (.var 0) (rt Fin.succ t)) (rn (fun _ => 0) (fun _ => j) C.φMemNat))
  | _, _, .memSet a b => rn Fin.elim0 ![a, b] C.φMemSet
  | _, _, .eqSet a b => rn Fin.elim0 ![a, b] C.φEqSet
  | _, _, .not φ => .not (tr C φ)
  | _, _, .and φ ψ => .and (tr C φ) (tr C ψ)
  | _, _, .exNat φ => .exNat (tr C φ)
  | _, _, .exSet φ => .exSet (.and (rn Fin.elim0 (fun _ => 0) C.φCode) (tr C φ))

lemma comp2 {k : ℕ} (σ : Fin k → Set ℕ) (a b : Fin k) : σ ∘ ![a, b] = ![σ a, σ b] := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · rw [Subsingleton.elim i 0]; rfl

lemma tr_eval (C : RealCoding D mn ms X) {m k : ℕ} (φ : SetFO m k) :
    ∀ (ρ : Fin m → ℕ) (u : Fin k → U), (∀ j, u j ∈ D) →
      ((tr C φ).eval (realsOf mn D) X ρ (C.rep ∘ u) ↔ φ.eval D mn ms X ρ u) := by
  induction φ with
  | eqNat a b => intros; simp only [tr, L2Formula.eval, SetFO.eval]
  | memOracle t => intros; simp only [tr, L2Formula.eval, SetFO.eval]
  | memNat t j =>
      intro ρ u h
      simp only [tr, L2Formula.eval, SetFO.eval, rn_eval, NatTerm.eval, rt_eval, Fin.cons_zero]
      have e : ∀ n : ℕ, (Fin.cons n ρ : Fin _ → ℕ) ∘ Fin.succ = ρ := fun n => by
        funext i; simp
      have e1 : ∀ n : ℕ, (Fin.cons n ρ : Fin _ → ℕ) ∘ (fun _ : Fin 1 => 0) = ![n] := fun n => by
        funext i; rw [Subsingleton.elim i 0]; rfl
      have e2 : (C.rep ∘ u) ∘ (fun _ : Fin 1 => j) = ![C.rep (u j)] := by
        funext i; rw [Subsingleton.elim i 0]; rfl
      simp only [e, e1, e2, exists_eq_left]
      exact C.φMemNat_spec _ _ (h j)
  | memSet a b =>
      intro ρ u h
      have e : ρ ∘ Fin.elim0 = Fin.elim0 := funext (fun i => i.elim0)
      simp only [tr, SetFO.eval, rn_eval, comp2, e]
      exact C.φMemSet_spec _ (h a) _ (h b)
  | eqSet a b =>
      intro ρ u h
      have e : ρ ∘ Fin.elim0 = Fin.elim0 := funext (fun i => i.elim0)
      simp only [tr, SetFO.eval, rn_eval, comp2, e]
      exact C.φEqSet_spec _ (h a) _ (h b)
  | not φ ih => intro ρ u h; simp only [tr, L2Formula.eval, SetFO.eval, ih ρ u h]
  | and φ ψ ih1 ih2 =>
      intro ρ u h; simp only [tr, L2Formula.eval, SetFO.eval, ih1 ρ u h, ih2 ρ u h]
  | exNat φ ih =>
      intro ρ u h; simp only [tr, L2Formula.eval, SetFO.eval]
      exact exists_congr (fun n => ih _ u h)
  | exSet φ ih =>
      intro ρ u h
      simp only [tr, L2Formula.eval, SetFO.eval, rn_eval]
      have e : ρ ∘ Fin.elim0 = Fin.elim0 := funext (fun i => i.elim0)
      have e1 : ∀ A : Set ℕ, (Fin.cons A (C.rep ∘ u) : Fin _ → Set ℕ) ∘ (fun _ : Fin 1 => 0) = ![A] :=
        fun A => by funext i; rw [Subsingleton.elim i 0]; rfl
      have e2 : ∀ v, (Fin.cons (C.rep v) (C.rep ∘ u) : Fin _ → Set ℕ) = C.rep ∘ Fin.cons v u := by
        intro v; funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
      have mem : ∀ v ∈ D, ∀ j, (Fin.cons v u : Fin _ → U) j ∈ D := by
        intro v hv j
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa using hv
        · simpa using h i
      simp only [e, e1]
      constructor
      · rintro ⟨A, hA, hc, he⟩
        obtain ⟨v, hv, rfl⟩ := (C.φCode_spec A hA).1 hc
        rw [e2] at he
        exact ⟨v, hv, (ih _ _ (mem v hv)).1 he⟩
      · rintro ⟨v, hv, he⟩
        refine ⟨C.rep v, C.rep_mem v hv, (C.φCode_spec _ (C.rep_mem v hv)).2 ⟨v, hv, rfl⟩, ?_⟩
        rw [e2]
        exact (ih _ _ (mem v hv)).2 he

lemma defeq (C : RealCoding D mn ms X) :
    DefRealsL2 (realsOf mn D) X = DefRealsFO D mn ms X := by
  ext A
  constructor
  · rintro ⟨k, φ, σ, hσ, h⟩
    choose u hu hu' using hσ
    refine ⟨k, toFO φ, u, hu, fun n => (h n).trans ?_⟩
    exact toFO_eval D mn ms X φ _ _ _ (fun j => ⟨hu j, hu' j⟩)
  · rintro ⟨k, ψ, u, hu, h⟩
    exact ⟨k, tr C ψ, C.rep ∘ u, fun j => C.rep_mem _ (hu j),
      fun n => (h n).trans (tr_eval C ψ _ u hu).symm⟩

lemma F_eq (X : Set ℕ) (α : Ordinal.{0}) : FefermanM X α = by
    classical
    exact
      if α = 0 then ∅
      else if h : ∃ β : Ordinal.{0}, α = Order.succ β then
        DefRealsL2 (FefermanM X (Classical.choose h)) X
      else
        ⋃ (β : Ordinal.{0}) (_ : β < α), FefermanM X β := by
  unfold FefermanM
  rw [WellFounded.fix_eq]

lemma F0 (X : Set ℕ) : FefermanM X 0 = ∅ := by
  rw [F_eq]; simp

lemma Fs (X : Set ℕ) (γ : Ordinal.{0}) :
    FefermanM X (Order.succ γ) = DefRealsL2 (FefermanM X γ) X := by
  have h0 : Order.succ γ ≠ 0 := ne_of_gt (lt_of_le_of_lt (zero_le (a := γ)) (Order.lt_succ γ))
  have h : ∃ β : Ordinal.{0}, Order.succ γ = Order.succ β := ⟨γ, rfl⟩
  rw [F_eq]
  rw [if_neg h0, dif_pos h]
  have := Order.succ_injective (Classical.choose_spec h)
  rw [← this]

lemma Fl (X : Set ℕ) (γ : Ordinal.{0}) (h0 : γ ≠ 0) (h : ¬ ∃ β : Ordinal.{0}, γ = Order.succ β) :
    FefermanM X γ = ⋃ (β : Ordinal.{0}) (_ : β < γ), FefermanM X β := by
  rw [F_eq, if_neg h0, dif_neg h]

lemma self_sub (S : Set (Set ℕ)) (X : Set ℕ) : S ⊆ DefRealsL2 S X := by
  intro A hA
  refine ⟨1, .memSet (.var 0) 0, ![A], fun j => ?_, fun n => ?_⟩
  · rw [Subsingleton.elim j 0]; exact hA
  · simp [L2Formula.eval, NatTerm.eval]

lemma mono (X : Set ℕ) (α : Ordinal.{0}) : ∀ β ≤ α, FefermanM X β ⊆ FefermanM X α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro β hβ
    rcases hβ.eq_or_lt with rfl | hlt
    · exact subset_rfl
    have h0 : α ≠ 0 := ne_of_gt (lt_of_le_of_lt (zero_le (a := β)) hlt)
    by_cases h : ∃ γ : Ordinal.{0}, α = Order.succ γ
    · obtain ⟨γ, rfl⟩ := h
      rw [Fs]
      exact (ih γ (Order.lt_succ γ) β (Order.lt_succ_iff.1 hlt)).trans (self_sub _ _)
    · rw [Fl X α h0 h]
      intro A hA
      exact Set.mem_iUnion₂.2 ⟨β, hlt, hA⟩

end OMA_H_S

open OMA.S_mo_484582 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_484582.main := by
  intro X U mn ms L α L0 Ls Ll
  refine ⟨mono X α, fun hC => ?_⟩
  have key : ∀ β ≤ α, FefermanM X β = realsOf mn (L β) := by
    intro β
    induction β using WellFoundedLT.induction with
    | ind β ih =>
      intro hβ
      by_cases h0 : β = 0
      · subst h0
        rw [F0, L0]
        ext A
        simp [realsOf]
      by_cases h : ∃ γ : Ordinal.{0}, β = Order.succ γ
      · obtain ⟨γ, rfl⟩ := h
        have hγ : γ < α := lt_of_lt_of_le (Order.lt_succ γ) hβ
        obtain ⟨C⟩ := hC γ hγ
        rw [Fs, ih γ (Order.lt_succ γ) hγ.le, Ls, defeq C]
      · rw [Fl X β h0 h, Ll β h0 (fun γ e => h ⟨γ, e⟩)]
        ext A
        constructor
        · intro hA
          obtain ⟨γ, hγ, hA⟩ := Set.mem_iUnion₂.1 hA
          rw [ih γ hγ (hγ.le.trans hβ)] at hA
          obtain ⟨u, hu, hu'⟩ := hA
          exact ⟨u, Set.mem_iUnion₂.2 ⟨γ, hγ, hu⟩, hu'⟩
        · rintro ⟨u, hu, hu'⟩
          obtain ⟨γ, hγ, hu⟩ := Set.mem_iUnion₂.1 hu
          refine Set.mem_iUnion₂.2 ⟨γ, hγ, ?_⟩
          rw [ih γ hγ (hγ.le.trans hβ)]
          exact ⟨u, hu, hu'⟩
  exact ⟨key, by rw [key α le_rfl]⟩
