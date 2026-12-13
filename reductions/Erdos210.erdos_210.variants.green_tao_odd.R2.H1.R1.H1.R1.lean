import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H1_R1

/-! Split by maximum line occupancy and transfer additive stability through the cubic chart. -/
namespace OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H1_R1_H1_R1

open EuclideanGeometry Finset
open scoped Classical

/-- Weak inverse problem away from lines carrying a third of the set. -/
def H1 : Prop :=
  ∃ K N : ℕ, ∀ s : Finset ℝ², N ≤ s.card → ¬Collinear ℝ (s : Set ℝ²) →
    (ordinaryLines s).card ≤ s.card →
    (∀ a b : ℝ², 3*(s.filter (· ∈ line[ℝ,a,b])).card < s.card) →
  ∃ (G : Type) (_inst : AddCommGroup G), ∃ S : Finset G, ∃ f : G → ℝ²,
    ∃ A B : ℝ, ∃ F : Finset ℝ², ∃ e : ℝ² → ℝ², ∃ d : ℝ² → ℝ,
      F ⊆ s ∧ Set.InjOn e (F : Set ℝ²) ∧
      (∀ x ≠ 0, (f x) 1^2 = (f x) 0^3+A*(f x) 0+B) ∧
      (∀ x ≠ 0, (f x) 1 ≠ 0 →
        let p := f x
        let m := (3*(p 0)^2+A)/(2*p 1);
        -(x+x) ≠ 0 ∧ f (-(x+x)) = !₂[m^2-2*p 0,p 1+m*(m^2-3*p 0)]) ∧
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → ∀ z ∈ F, z ∈ line[ℝ,a,b] → e z ∈ line[ℝ,e a,e b]) ∧
      (∀ a ∈ F, ∀ b ∈ F, e b 0 ≠ e a 0 → ∀ z ∈ s \ F, z ∈ line[ℝ,a,b] →
        e b 1-e a 1 = d z*(e b 0-e a 0)) ∧
      (S.erase 0).image f = F.image e ∧ (s \ F).card ≤ K ∧ ((S ×ˢ S).filter fun z ↦ -(z.1 + z.2) ∉ S).card ≤ K*S.card


/-- In the intermediate rich-line range, identify the polygon. -/
def H2 : Prop :=
  ∃ K N : ℕ, ∀ s : Finset ℝ², N ≤ s.card → ¬Collinear ℝ (s : Set ℝ²) →
    (ordinaryLines s).card ≤ s.card →
    ∀ a b : ℝ², let r := (s.filter (· ∈ line[ℝ,a,b])).card
    s.card ≤ 3*r → 2*r ≤ s.card+1 →
    (∃ m : ℕ, 3 ≤ m ∧ ∃ g : Matrix (Fin 3) (Fin 3) ℝ, g.det ≠ 0 ∧
      let t (j : ℕ) := Real.pi*j/m
      let J := Finset.range m
      let X := (J.image fun j ↦ ![Real.cos (2*t j),Real.sin (2*t j),1]) ∪
        (J.image fun j ↦ ![-Real.sin (t j),Real.cos (t j),0])
      let v := g.mulVec
      let inf := X.filter fun z ↦ v z 2=0
      let R := (X \ inf).image fun z ↦ !₂[v z 0/v z 2,v z 1/v z 2]
      (s \ R).card + (R \ s).card + inf.card ≤ K)

/-- Finite additive stability for the operation taking a pair to its third point. -/
def H3 : Prop :=
  ∀ K : ℕ, ∃ C : ℕ, ∀ (G : Type) [AddCommGroup G] (S : Finset G),
    ((S ×ˢ S).filter fun z ↦ -(z.1 + z.2) ∉ S).card ≤ K*S.card → ∃ U : Finset G,
      (∀ x ∈ U, ∀ y ∈ U, -(x+y) ∈ U) ∧ (U \ S).card + (S \ U).card ≤ C

lemma transfer {G : Type} [AddCommGroup G] (S U : Finset G) (f : G → ℝ²) :
    ((U.erase 0).image f \ (S.erase 0).image f).card ≤ (U \ S).card := by
  apply le_trans _ (card_image_le (s := U \ S) (f := f))
  apply card_le_card
  intro p hp
  obtain ⟨hu,hs⟩ := mem_sdiff.mp hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨hn,h⟩ := mem_erase.mp hx
  exact mem_image_of_mem _ (mem_sdiff.mpr ⟨h,fun hh ↦
    hs (mem_image_of_mem _ (mem_erase.mpr ⟨hn,hh⟩))⟩)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H1_R1.H1 := by
  rintro ⟨K,N,weak⟩ ⟨B,M,poly⟩ stability
  obtain ⟨C,repair⟩ := stability K
  refine ⟨K+C+B+2,N+M,fun s hn hc ho ↦ ?_⟩
  by_cases rich : ∃ a b : ℝ², s.card ≤ 3*(s.filter (· ∈ line[ℝ,a,b])).card
  · obtain ⟨a,b,ha⟩ := rich
    let L := line[ℝ,a,b]
    let A := s.filter (· ∈ L)
    let T := s.filter (· ∉ L)
    change s.card ≤ 3*A.card at ha
    by_cases mid : 2*A.card ≤ s.card+1
    · obtain ⟨m,hm,g,hg,hbudget⟩ := poly s (by omega) hc ho a b ha mid
      exact Or.inr (Or.inl ⟨m,hm,g,hg,le_trans hbudget (by omega)⟩)
    have split : A.card + T.card = s.card := card_filter_add_card_filter_not _
    have mix := OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2.mixed_secant_bound s L
    change T.card * (A.card - (T.card - 1)) ≤ _ at mix
    have small : T.card ≤ 2 := by
      by_contra! ht
      have eq : A.card - (T.card - 1) = A.card - T.card + 1 := by omega
      rw [eq] at mix
      have prod := Nat.mul_le_mul (show 2 ≤ A.card - T.card by omega)
        (le_refl (T.card - 1))
      have iden : (A.card - T.card)*(T.card - 1) + (A.card - T.card) =
          T.card*(A.card - T.card) := by
        rw [← Nat.mul_succ, (show (T.card - 1).succ = T.card by omega), Nat.mul_comm]
      rw [Nat.mul_add, Nat.mul_one] at mix
      omega
    left
    refine ⟨a,b,?_⟩
    change s.card ≤ A.card + _
    omega
  push Not at rich
  obtain ⟨G,inst,S,f,A,D,F,e,d,sub,inj,curve,tanLaw,inc,ideal,he,off,bad⟩ :=
    weak s (by omega) hc ho rich
  obtain ⟨U,closed,cost⟩ := repair G S bad
  right
  right
  refine ⟨A,D,(U.erase 0).image f,F,e,d,sub,inj,?_,?_,inc,ideal,?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact curve x (mem_erase.mp hx).1
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨hne,hu⟩ := mem_erase.mp hx
    intro hy
    obtain ⟨hnz,eq⟩ := tanLaw x hne hy
    exact mem_image.mpr ⟨_,mem_erase.mpr ⟨hnz,closed x hu x hu⟩,eq⟩
  · rw [← he]
    have h₁ := transfer S U f
    have h₂ := transfer U S f
    omega

end OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H1_R1_H1_R1
