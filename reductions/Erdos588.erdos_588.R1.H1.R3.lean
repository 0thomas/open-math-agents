import OMAReductions.R_Erdos588_erdos_588_R1

namespace OMA.R_Erdos588_erdos_588_R1_H1_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

private lemma descend {X Y : Type} (T : Finset X) (f : X → Y)
    (hf : Set.InjOn f (T : Set X)) (g : X → ℝˣ) :
    ∃ h : Y → ℝˣ, ∀ p ∈ T, h (f p) = g p := by
  use fun y => if e : ∃ p ∈ T, f p = y then g e.choose else 1
  intro p hp
  have e : ∃ q ∈ T, f q = f p := ⟨p,hp,rfl⟩
  dsimp only
  rw [dif_pos e]
  exact congrArg g (hf e.choose_spec.1 hp e.choose_spec.2)

/-- Geometric problem with a linear budget of exceptional cycles. Each
record carries its own two affine coordinates. The exceptional cycles
are indexed by their three incident records. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ m C : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor (k+1) (S : Set ℝ²) →
      δ * (S.card : ℝ)^2 ≤ (linesWithPointsFor k (S : Set ℝ²)).ncard →
    ∃ T : Finset (S × S × S), ExplicitDisjoint T ∧ η * (S.card : ℝ)^2 ≤ T.card ∧
      (T : Set (S × S × S)).InjOn (fun p => line[ℝ,(p.1 : ℝ²),(p.2.1 : ℝ²)]) ∧
      (∀ p ∈ T, p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
        line[ℝ,(p.1 : ℝ²),(p.2.1 : ℝ²)] ∈ linesWithPointsFor k (S : Set ℝ²)) ∧
      ∃ (A B : S × S × S → ℝˣ) (K : Finset ℝˣ)
        (E : Finset ((S × S × S) × (S × S × S) × (S × S × S))),
        K.card ≤ m ∧ E.card ≤ C * T.card ∧
        (∀ p ∈ T, (A p : ℝ) + (B p : ℝ) = 1 ∧
          (A p : ℝ) • (p.1 : ℝ²) + (B p : ℝ) • (p.2.1 : ℝ²) = (p.2.2 : ℝ²)) ∧
        ∀ p ∈ T, ∀ q ∈ T, ∀ r ∈ T,
          p.1 = q.1 → p.2.1 = r.2.1 → q.2.2 = r.2.2 →
          A q * (B p / A p) / B r ∈ K ∨ ((p,q,r) ∈ E ∧ p ≠ q)

/-- Sparse forbidden triples admit a positive-density independent set.
One can just take the graph on the first two coordinates and apply
the average-degree independent set bound. -/
def H2 : Prop :=
  ∀ C : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ (X : Type) (T : Finset X) (E : Finset (X × X × X)),
    E.card ≤ C * T.card →
    ∃ U ⊆ T, ρ * T.card ≤ (U.card : ℝ) ∧
      ∀ p ∈ U, ∀ q ∈ U, ∀ r ∈ U, (p,q,r) ∈ E → p = q

theorem main : H1 → H2 → OMA.R_Erdos588_erdos_588_R1.H1 := by
  intro geom thin k hk δ hδ
  obtain ⟨m,C,η,hη,N,hN⟩ := geom k hk δ hδ
  obtain ⟨ρ,hρ,hthin⟩ := thin C
  refine ⟨m,ρ * η,mul_pos hρ hη,N,?_⟩
  intro S hn hc hd
  obtain ⟨T,ht,hs,hi,hl,A,B,K,E,hm,he,ha,hcycle⟩ := hN S hn hc hd
  obtain ⟨U,hu,hsize,hfree⟩ := hthin _ T E he
  obtain ⟨a,ea⟩ := descend T (fun p => (p.1,p.2.2)) (by
    rintro ⟨x,y,z⟩ hp ⟨x',y',z'⟩ hq h
    change (x,z) = (x',z') at h
    cases h
    rw [ht.inj₁ hp hq]) A
  obtain ⟨b,eb⟩ := descend T (fun p => p.2) (by
    rintro ⟨x,y,z⟩ hp ⟨x',y',z'⟩ hq h
    change (y,z) = (y',z') at h
    cases h
    rw [ht.inj₀ hp hq]) B
  obtain ⟨d,ed⟩ := descend T (fun p => (p.1,p.2.1)) (by
    rintro ⟨x,y,z⟩ hp ⟨x',y',z'⟩ hq h
    change (x,y) = (x',y') at h
    cases h
    rw [ht.inj₂ hp hq]) (fun p => B p / A p)
  refine ⟨U,?_,?_,hi.mono (fun _ hp => hu hp),
    fun p hp => hl p (hu hp),fun x z => a (x,z),fun y z => b (y,z),
    fun x y => d (x,y),K,?_,hm,?_⟩
  · exact ⟨fun _ _ _ _ hp hq => ht.inj₀ (hu hp) (hu hq),
      fun _ _ _ _ hp hq => ht.inj₁ (hu hp) (hu hq),
      fun _ _ _ _ hp hq => ht.inj₂ (hu hp) (hu hq)⟩
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hs hρ.le).trans hsize
  · intro p hp
    dsimp only
    rw [ea p (hu hp), eb p (hu hp), ed p (hu hp)]
    exact ⟨(ha p (hu hp)).1,(ha p (hu hp)).2,rfl⟩
  · rintro x y z ⟨u,hp⟩ ⟨v,hq⟩ ⟨w,hr⟩
    have e := hcycle _ (hu hp) _ (hu hq) _ (hu hr) rfl rfl rfl
    have eq := ea _ (hu hq)
    have er := eb _ (hu hr)
    have ep := ed _ (hu hp)
    dsimp only at eq er ep
    dsimp only
    rw [eq,ep,er]
    exact e.resolve_right fun h => h.2 (hfree _ hp _ hq _ hr h.1)

end OMA.R_Erdos588_erdos_588_R1_H1_R3
