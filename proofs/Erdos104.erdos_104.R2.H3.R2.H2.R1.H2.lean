import OMAReductions.R_Erdos104_erdos_104_R2_H3_R2_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

open scoped EuclideanGeometry Classical
open Finset SimpleGraph

private lemma meetOne {α : Type} [DecidableEq α] {s t : Finset α} {x : α}
    (h : (s ∩ t).card ≤ 1) (hs : x ∈ s) (ht : x ∈ t) :
    s ∩ t = {x} := by
  have hx := mem_inter.mpr ⟨hs, ht⟩
  ext y
  rw [mem_singleton]
  exact ⟨fun hy => card_le_one_iff.mp h hy hx, fun e => e.symm ▸ hx⟩

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos104_erdos_104_R2_H3_R2_H2_R1.H2 := by
  intro ε he
  let b := triangleRemovalBound ε
  have hb : 0 < b := triangleRemovalBound_pos he
  obtain ⟨N, hn⟩ := exists_nat_gt (2 / b)
  refine ⟨b / 2, by positivity, N, ?_⟩
  intro P D T hN ht hl hd
  let S : ℝ² → Finset P := fun i => (T i).subtype (· ∈ P)
  have sc (i : ℝ²) (hi : i ∈ D) : (S i).card = 3 := by
    unfold S
    rw [card_subtype, filter_true_of_mem (fun x hx => (ht i hi).1 hx), (ht i hi).2]
  have lin {i j : ℝ²} (hi : i ∈ D) (hj : j ∈ D) (h : i ≠ j) :
      (S i ∩ S j).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x y hx hy
    simp only [S, mem_inter, mem_subtype] at hx hy
    exact Subtype.ext (card_le_one_iff.mp (hl i hi j hj h)
      (mem_inter.mpr hx) (mem_inter.mpr hy))
  have pairs : ∀ i ∈ D, ∃ p : P × P, p.1 ∈ S i ∧ p.2 ∈ S i ∧ p.1 ≠ p.2 := by
    intro i hi
    obtain ⟨x,y,z,h,_,_,e⟩ := card_eq_three.mp (sc i hi)
    exact ⟨(x,y), by simp [e], by simp [e], h⟩
  have pn : 0 < P.card := Nat.cast_pos (α := ℝ) |>.mp ((by positivity : 0 < 2 / b).trans (hn.trans_le (Nat.cast_le.mpr hN)))
  haveI : Nonempty P := (card_pos.mp pn).to_subtype
  choose! f hf using pairs
  have inj : Set.InjOn f D := by
    intro i hi j hj eq
    by_contra ne
    have a := hf j hj
    rw [← eq] at a
    exact (hf i hi).2.2 (card_le_one_iff.mp (lin hi hj ne)
      (mem_inter.mpr ⟨(hf i hi).1,a.1⟩) (mem_inter.mpr ⟨(hf i hi).2.1,a.2.1⟩))
  have small : D.card ≤ P.card ^ 2 := by
    rw [← card_image_of_injOn inj]
    simpa [sq] using (D.image f).card_le_univ
  let G : SimpleGraph P := {
    Adj := fun x y => x ≠ y ∧ ∃ i ∈ D, x ∈ S i ∧ y ∈ S i
    symm := by
      constructor
      rintro x y ⟨h,i,hi,a,c⟩
      exact ⟨h.symm,i,hi,c,a⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have far : G.FarFromTriangleFree ε := by
    apply farFromTriangleFree_of_disjoint_triangles (D.image S)
    · intro s hs
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
      exact mem_cliqueFinset_iff.mpr ⟨fun x hx y hy ne => ⟨ne,i,hi,hx,hy⟩, sc i hi⟩
    · intro s hs t hts ne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hts
      simpa only [coe_inter] using card_le_one_iff_subsingleton.mp
        (lin hi hj (ne_of_apply_ne S ne))
    · have si : Set.InjOn S D := by
        intro i hi j hj eq
        by_contra ne
        have l := lin hi hj ne
        rw [eq, inter_self, sc j hj] at l
        omega
      rw [card_image_of_injOn si, Fintype.card_coe, Nat.cast_pow]
      exact hd.le
  have lower := far.le_card_cliqueFinset
  rw [Fintype.card_coe] at lower
  let L := (D ×ˢ (D ×ˢ D)).filter fun s =>
        (T s.1 ∩ T s.2.1).Nonempty ∧
        (T s.2.1 ∩ T s.2.2).Nonempty ∧
        (T s.2.2 ∩ T s.1).Nonempty ∧
        T s.1 ∩ T s.2.1 ∩ T s.2.2 = ∅
  let F := fun s : ℝ² × ℝ² × ℝ² =>
    (S s.1 ∩ S s.2.1) ∪ (S s.2.1 ∩ S s.2.2) ∪ (S s.2.2 ∩ S s.1)
  have cover : G.cliqueFinset 3 ⊆ D.image S ∪ L.image F := by
    intro s hs
    have cl := mem_cliqueFinset_iff.mp hs
    obtain ⟨x,y,z,⟨xy,i,hi,xi,yi⟩,⟨xz,j,hj,xj,zj⟩,⟨yz,k,hk,yk,zk⟩,rfl⟩ :=
      is3Clique_iff.mp cl
    rw [mem_union]
    have orig (a : ℝ²) (ha : a ∈ D) (u : x ∈ S a) (v : y ∈ S a) (w : z ∈ S a) :
        ({x,y,z} : Finset P) ∈ D.image S := by
      refine mem_image.mpr ⟨a,ha, Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
      · intro p hp
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      · rw [sc a ha, cl.card_eq]
    by_cases ij : i = j
    · exact Or.inl (orig i hi xi yi (ij.symm ▸ zj))
    by_cases jk : j = k
    · exact Or.inl (orig j hj xj (jk.symm ▸ yk) zj)
    by_cases ki : k = i
    · exact Or.inl (orig k hk (ki.symm ▸ xi) yk zk)
    right
    refine mem_image.mpr ⟨(i,j,k), mem_filter.mpr ⟨mem_product.mpr
      ⟨hi,mem_product.mpr ⟨hj,hk⟩⟩, ?_⟩, ?_⟩
    · simp only [S, mem_subtype] at xi yi xj zj yk zk
      refine ⟨⟨x.val,mem_inter.mpr ⟨xi,xj⟩⟩,⟨z.val,mem_inter.mpr ⟨zj,zk⟩⟩,
        ⟨y.val,mem_inter.mpr ⟨yk,yi⟩⟩, ?_⟩
      change T i ∩ T j ∩ T k = ∅
      rw [meetOne (hl i hi j hj ij) xi xj]
      apply eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨ha,hak⟩ := mem_inter.mp ha
      obtain rfl := mem_singleton.mp ha
      exact xy (Subtype.ext (card_le_one_iff.mp (hl k hk i hi ki)
        (mem_inter.mpr ⟨hak,xi⟩) (mem_inter.mpr ⟨yk,yi⟩)))
    · simp only [F, meetOne (lin hi hj ij) xi xj, meetOne (lin hj hk jk) zj zk,
        meetOne (lin hk hi ki) yk yi]
      ext a
      simp [or_comm, or_left_comm, or_assoc]
  have upper : (G.cliqueFinset 3).card ≤ P.card ^ 2 + L.card :=
    (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans small) card_image_le))
  have u : ((G.cliqueFinset 3).card : ℝ) ≤ (P.card : ℝ)^2 + L.card := by
    exact_mod_cast upper
  have h := (div_lt_iff₀ hb).mp (hn.trans_le (Nat.cast_le.mpr hN))
  have pos : (0 : ℝ) < P.card := (by positivity : 0 < 2 / b).trans
    (hn.trans_le (Nat.cast_le.mpr hN))
  change b * (P.card : ℝ)^3 ≤ _ at lower
  change b / 2 * (P.card : ℝ)^3 < (L.card : ℝ)
  linarith [mul_lt_mul_of_pos_right h (pow_pos pos 2)]
