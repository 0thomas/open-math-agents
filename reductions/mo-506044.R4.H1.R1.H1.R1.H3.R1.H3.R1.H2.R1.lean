import OMAReductions.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib
/-! An exhaustive classification of multisets of four two-element sets.
The only equivalences used are relabeling, permuting the four sets, and
reversing the order in which a two-element set is written. -/

namespace MOnine
open Finset
variable {ι : Type} [DecidableEq ι]

lemma addEdge2 (x0 x1 : ι) (F : Finset ι → Prop)
    (p01 : F {x0,x1})
    (p0 : ∀ y, x0 ≠ y → x1 ≠ y → F {x0,y})
    (p1 : ∀ y, x0 ≠ y → x1 ≠ y → F {x1,y})
    (fresh : ∀ y z, x0 ≠ y → x0 ≠ z → x1 ≠ y → x1 ≠ z → y ≠ z → F {y,z})
    (E : Finset ι) (he : E.card = 2) : F E := by
  obtain ⟨y,z,hyz,rfl⟩ := card_eq_two.mp he
  have one (v : ι) (g0 : x0 ≠ v) (g1 : x1 ≠ v) (w : ι) (hvw : v ≠ w) : F {v,w} := by
    by_cases e0 : x0 = w
    · rw [← e0,pair_comm]
      exact p0 v g0 g1
    by_cases e1 : x1 = w
    · rw [← e1,pair_comm]
      exact p1 v g0 g1
    exact fresh v w g0 e0 g1 e1 hvw
  by_cases a0 : x0 = y
  · subst y
    have b0 := hyz
    by_cases b1 : x1 = z
    · rw [← b1]; exact p01
    exact p0 z b0 b1
  by_cases a1 : x1 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p01
    have b1 := hyz
    exact p1 z b0 b1
  exact one y a0 a1 z hyz

lemma addEdge3 (x0 x1 x2 : ι) (F : Finset ι → Prop)
    (p01 : F {x0,x1})
    (p02 : F {x0,x2})
    (p12 : F {x1,x2})
    (p0 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → F {x0,y})
    (p1 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → F {x1,y})
    (p2 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → F {x2,y})
    (fresh : ∀ y z, x0 ≠ y → x0 ≠ z → x1 ≠ y → x1 ≠ z → x2 ≠ y → x2 ≠ z → y ≠ z → F {y,z})
    (E : Finset ι) (he : E.card = 2) : F E := by
  obtain ⟨y,z,hyz,rfl⟩ := card_eq_two.mp he
  have one (v : ι) (g0 : x0 ≠ v) (g1 : x1 ≠ v) (g2 : x2 ≠ v) (w : ι) (hvw : v ≠ w) : F {v,w} := by
    by_cases e0 : x0 = w
    · rw [← e0,pair_comm]
      exact p0 v g0 g1 g2
    by_cases e1 : x1 = w
    · rw [← e1,pair_comm]
      exact p1 v g0 g1 g2
    by_cases e2 : x2 = w
    · rw [← e2,pair_comm]
      exact p2 v g0 g1 g2
    exact fresh v w g0 e0 g1 e1 g2 e2 hvw
  by_cases a0 : x0 = y
  · subst y
    have b0 := hyz
    by_cases b1 : x1 = z
    · rw [← b1]; exact p01
    by_cases b2 : x2 = z
    · rw [← b2]; exact p02
    exact p0 z b0 b1 b2
  by_cases a1 : x1 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p01
    have b1 := hyz
    by_cases b2 : x2 = z
    · rw [← b2]; exact p12
    exact p1 z b0 b1 b2
  by_cases a2 : x2 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p02
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p12
    have b2 := hyz
    exact p2 z b0 b1 b2
  exact one y a0 a1 a2 z hyz

lemma addEdge4 (x0 x1 x2 x3 : ι) (F : Finset ι → Prop)
    (p01 : F {x0,x1})
    (p02 : F {x0,x2})
    (p03 : F {x0,x3})
    (p12 : F {x1,x2})
    (p13 : F {x1,x3})
    (p23 : F {x2,x3})
    (p0 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → F {x0,y})
    (p1 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → F {x1,y})
    (p2 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → F {x2,y})
    (p3 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → F {x3,y})
    (fresh : ∀ y z, x0 ≠ y → x0 ≠ z → x1 ≠ y → x1 ≠ z → x2 ≠ y → x2 ≠ z → x3 ≠ y → x3 ≠ z → y ≠ z → F {y,z})
    (E : Finset ι) (he : E.card = 2) : F E := by
  obtain ⟨y,z,hyz,rfl⟩ := card_eq_two.mp he
  have one (v : ι) (g0 : x0 ≠ v) (g1 : x1 ≠ v) (g2 : x2 ≠ v) (g3 : x3 ≠ v) (w : ι) (hvw : v ≠ w) : F {v,w} := by
    by_cases e0 : x0 = w
    · rw [← e0,pair_comm]
      exact p0 v g0 g1 g2 g3
    by_cases e1 : x1 = w
    · rw [← e1,pair_comm]
      exact p1 v g0 g1 g2 g3
    by_cases e2 : x2 = w
    · rw [← e2,pair_comm]
      exact p2 v g0 g1 g2 g3
    by_cases e3 : x3 = w
    · rw [← e3,pair_comm]
      exact p3 v g0 g1 g2 g3
    exact fresh v w g0 e0 g1 e1 g2 e2 g3 e3 hvw
  by_cases a0 : x0 = y
  · subst y
    have b0 := hyz
    by_cases b1 : x1 = z
    · rw [← b1]; exact p01
    by_cases b2 : x2 = z
    · rw [← b2]; exact p02
    by_cases b3 : x3 = z
    · rw [← b3]; exact p03
    exact p0 z b0 b1 b2 b3
  by_cases a1 : x1 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p01
    have b1 := hyz
    by_cases b2 : x2 = z
    · rw [← b2]; exact p12
    by_cases b3 : x3 = z
    · rw [← b3]; exact p13
    exact p1 z b0 b1 b2 b3
  by_cases a2 : x2 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p02
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p12
    have b2 := hyz
    by_cases b3 : x3 = z
    · rw [← b3]; exact p23
    exact p2 z b0 b1 b2 b3
  by_cases a3 : x3 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p03
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p13
    by_cases b2 : x2 = z
    · rw [← b2,pair_comm]; exact p23
    have b3 := hyz
    exact p3 z b0 b1 b2 b3
  exact one y a0 a1 a2 a3 z hyz

lemma addEdge5 (x0 x1 x2 x3 x4 : ι) (F : Finset ι → Prop)
    (p01 : F {x0,x1})
    (p02 : F {x0,x2})
    (p03 : F {x0,x3})
    (p04 : F {x0,x4})
    (p12 : F {x1,x2})
    (p13 : F {x1,x3})
    (p14 : F {x1,x4})
    (p23 : F {x2,x3})
    (p24 : F {x2,x4})
    (p34 : F {x3,x4})
    (p0 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → F {x0,y})
    (p1 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → F {x1,y})
    (p2 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → F {x2,y})
    (p3 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → F {x3,y})
    (p4 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → F {x4,y})
    (fresh : ∀ y z, x0 ≠ y → x0 ≠ z → x1 ≠ y → x1 ≠ z → x2 ≠ y → x2 ≠ z → x3 ≠ y → x3 ≠ z → x4 ≠ y → x4 ≠ z → y ≠ z → F {y,z})
    (E : Finset ι) (he : E.card = 2) : F E := by
  obtain ⟨y,z,hyz,rfl⟩ := card_eq_two.mp he
  have one (v : ι) (g0 : x0 ≠ v) (g1 : x1 ≠ v) (g2 : x2 ≠ v) (g3 : x3 ≠ v) (g4 : x4 ≠ v) (w : ι) (hvw : v ≠ w) : F {v,w} := by
    by_cases e0 : x0 = w
    · rw [← e0,pair_comm]
      exact p0 v g0 g1 g2 g3 g4
    by_cases e1 : x1 = w
    · rw [← e1,pair_comm]
      exact p1 v g0 g1 g2 g3 g4
    by_cases e2 : x2 = w
    · rw [← e2,pair_comm]
      exact p2 v g0 g1 g2 g3 g4
    by_cases e3 : x3 = w
    · rw [← e3,pair_comm]
      exact p3 v g0 g1 g2 g3 g4
    by_cases e4 : x4 = w
    · rw [← e4,pair_comm]
      exact p4 v g0 g1 g2 g3 g4
    exact fresh v w g0 e0 g1 e1 g2 e2 g3 e3 g4 e4 hvw
  by_cases a0 : x0 = y
  · subst y
    have b0 := hyz
    by_cases b1 : x1 = z
    · rw [← b1]; exact p01
    by_cases b2 : x2 = z
    · rw [← b2]; exact p02
    by_cases b3 : x3 = z
    · rw [← b3]; exact p03
    by_cases b4 : x4 = z
    · rw [← b4]; exact p04
    exact p0 z b0 b1 b2 b3 b4
  by_cases a1 : x1 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p01
    have b1 := hyz
    by_cases b2 : x2 = z
    · rw [← b2]; exact p12
    by_cases b3 : x3 = z
    · rw [← b3]; exact p13
    by_cases b4 : x4 = z
    · rw [← b4]; exact p14
    exact p1 z b0 b1 b2 b3 b4
  by_cases a2 : x2 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p02
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p12
    have b2 := hyz
    by_cases b3 : x3 = z
    · rw [← b3]; exact p23
    by_cases b4 : x4 = z
    · rw [← b4]; exact p24
    exact p2 z b0 b1 b2 b3 b4
  by_cases a3 : x3 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p03
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p13
    by_cases b2 : x2 = z
    · rw [← b2,pair_comm]; exact p23
    have b3 := hyz
    by_cases b4 : x4 = z
    · rw [← b4]; exact p34
    exact p3 z b0 b1 b2 b3 b4
  by_cases a4 : x4 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p04
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p14
    by_cases b2 : x2 = z
    · rw [← b2,pair_comm]; exact p24
    by_cases b3 : x3 = z
    · rw [← b3,pair_comm]; exact p34
    have b4 := hyz
    exact p4 z b0 b1 b2 b3 b4
  exact one y a0 a1 a2 a3 a4 z hyz

lemma addEdge6 (x0 x1 x2 x3 x4 x5 : ι) (F : Finset ι → Prop)
    (p01 : F {x0,x1})
    (p02 : F {x0,x2})
    (p03 : F {x0,x3})
    (p04 : F {x0,x4})
    (p05 : F {x0,x5})
    (p12 : F {x1,x2})
    (p13 : F {x1,x3})
    (p14 : F {x1,x4})
    (p15 : F {x1,x5})
    (p23 : F {x2,x3})
    (p24 : F {x2,x4})
    (p25 : F {x2,x5})
    (p34 : F {x3,x4})
    (p35 : F {x3,x5})
    (p45 : F {x4,x5})
    (p0 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x0,y})
    (p1 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x1,y})
    (p2 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x2,y})
    (p3 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x3,y})
    (p4 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x4,y})
    (p5 : ∀ y, x0 ≠ y → x1 ≠ y → x2 ≠ y → x3 ≠ y → x4 ≠ y → x5 ≠ y → F {x5,y})
    (fresh : ∀ y z, x0 ≠ y → x0 ≠ z → x1 ≠ y → x1 ≠ z → x2 ≠ y → x2 ≠ z → x3 ≠ y → x3 ≠ z → x4 ≠ y → x4 ≠ z → x5 ≠ y → x5 ≠ z → y ≠ z → F {y,z})
    (E : Finset ι) (he : E.card = 2) : F E := by
  obtain ⟨y,z,hyz,rfl⟩ := card_eq_two.mp he
  have one (v : ι) (g0 : x0 ≠ v) (g1 : x1 ≠ v) (g2 : x2 ≠ v) (g3 : x3 ≠ v) (g4 : x4 ≠ v) (g5 : x5 ≠ v) (w : ι) (hvw : v ≠ w) : F {v,w} := by
    by_cases e0 : x0 = w
    · rw [← e0,pair_comm]
      exact p0 v g0 g1 g2 g3 g4 g5
    by_cases e1 : x1 = w
    · rw [← e1,pair_comm]
      exact p1 v g0 g1 g2 g3 g4 g5
    by_cases e2 : x2 = w
    · rw [← e2,pair_comm]
      exact p2 v g0 g1 g2 g3 g4 g5
    by_cases e3 : x3 = w
    · rw [← e3,pair_comm]
      exact p3 v g0 g1 g2 g3 g4 g5
    by_cases e4 : x4 = w
    · rw [← e4,pair_comm]
      exact p4 v g0 g1 g2 g3 g4 g5
    by_cases e5 : x5 = w
    · rw [← e5,pair_comm]
      exact p5 v g0 g1 g2 g3 g4 g5
    exact fresh v w g0 e0 g1 e1 g2 e2 g3 e3 g4 e4 g5 e5 hvw
  by_cases a0 : x0 = y
  · subst y
    have b0 := hyz
    by_cases b1 : x1 = z
    · rw [← b1]; exact p01
    by_cases b2 : x2 = z
    · rw [← b2]; exact p02
    by_cases b3 : x3 = z
    · rw [← b3]; exact p03
    by_cases b4 : x4 = z
    · rw [← b4]; exact p04
    by_cases b5 : x5 = z
    · rw [← b5]; exact p05
    exact p0 z b0 b1 b2 b3 b4 b5
  by_cases a1 : x1 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p01
    have b1 := hyz
    by_cases b2 : x2 = z
    · rw [← b2]; exact p12
    by_cases b3 : x3 = z
    · rw [← b3]; exact p13
    by_cases b4 : x4 = z
    · rw [← b4]; exact p14
    by_cases b5 : x5 = z
    · rw [← b5]; exact p15
    exact p1 z b0 b1 b2 b3 b4 b5
  by_cases a2 : x2 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p02
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p12
    have b2 := hyz
    by_cases b3 : x3 = z
    · rw [← b3]; exact p23
    by_cases b4 : x4 = z
    · rw [← b4]; exact p24
    by_cases b5 : x5 = z
    · rw [← b5]; exact p25
    exact p2 z b0 b1 b2 b3 b4 b5
  by_cases a3 : x3 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p03
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p13
    by_cases b2 : x2 = z
    · rw [← b2,pair_comm]; exact p23
    have b3 := hyz
    by_cases b4 : x4 = z
    · rw [← b4]; exact p34
    by_cases b5 : x5 = z
    · rw [← b5]; exact p35
    exact p3 z b0 b1 b2 b3 b4 b5
  by_cases a4 : x4 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p04
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p14
    by_cases b2 : x2 = z
    · rw [← b2,pair_comm]; exact p24
    by_cases b3 : x3 = z
    · rw [← b3,pair_comm]; exact p34
    have b4 := hyz
    by_cases b5 : x5 = z
    · rw [← b5]; exact p45
    exact p4 z b0 b1 b2 b3 b4 b5
  by_cases a5 : x5 = y
  · subst y
    by_cases b0 : x0 = z
    · rw [← b0,pair_comm]; exact p05
    by_cases b1 : x1 = z
    · rw [← b1,pair_comm]; exact p15
    by_cases b2 : x2 = z
    · rw [← b2,pair_comm]; exact p25
    by_cases b3 : x3 = z
    · rw [← b3,pair_comm]; exact p35
    by_cases b4 : x4 = z
    · rw [← b4,pair_comm]; exact p45
    have b5 := hyz
    exact p5 z b0 b1 b2 b3 b4 b5
  exact one y a0 a1 a2 a3 a4 a5 z hyz

set_option maxHeartbeats 2000000 in
theorem classify (P : Finset ι → Finset ι → Finset ι → Finset ι → Prop)
    (ab : ∀ A B C D, P A B C D → P B A C D)
    (bc : ∀ A B C D, P A B C D → P A C B D)
    (cd : ∀ A B C D, P A B C D → P A B D C)
    (case1 : ∀ (x0 x1 : ι), x0 ≠ x1 → P {x0,x1} {x0,x1} {x0,x1} {x0,x1})
    (case2 : ∀ (x0 x1 x2 : ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → P {x0,x1} {x0,x1} {x0,x1} {x0,x2})
    (case3 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x1} {x0,x1} {x2,x3})
    (case4 : ∀ (x0 x1 x2 : ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → P {x0,x1} {x0,x1} {x0,x2} {x0,x2})
    (case5 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x1} {x0,x2} {x0,x3})
    (case6 : ∀ (x0 x1 x2 : ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → P {x0,x1} {x0,x1} {x0,x2} {x1,x2})
    (case7 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x1} {x0,x2} {x1,x3})
    (case8 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x1} {x0,x2} {x2,x3})
    (case9 : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x1} {x0,x2} {x3,x4})
    (case10 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x1} {x2,x3} {x2,x3})
    (case11 : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x1} {x2,x3} {x2,x4})
    (case12 : ∀ (x0 x1 x2 x3 x4 x5 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → P {x0,x1} {x0,x1} {x2,x3} {x4,x5})
    (case13 : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x2} {x0,x3} {x0,x4})
    (case14 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x2} {x0,x3} {x1,x2})
    (case15 : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x2} {x0,x3} {x1,x4})
    (case16 : ∀ (x0 x1 x2 x3 x4 x5 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → P {x0,x1} {x0,x2} {x0,x3} {x4,x5})
    (case17 : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x2} {x1,x2} {x3,x4})
    (case18 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → P {x0,x1} {x0,x2} {x1,x3} {x2,x3})
    (case19 : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → P {x0,x1} {x0,x2} {x1,x3} {x2,x4})
    (case20 : ∀ (x0 x1 x2 x3 x4 x5 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → P {x0,x1} {x0,x2} {x1,x3} {x4,x5})
    (case21 : ∀ (x0 x1 x2 x3 x4 x5 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → P {x0,x1} {x0,x2} {x3,x4} {x3,x5})
    (case22 : ∀ (x0 x1 x2 x3 x4 x5 x6 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x0 ≠ x6 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x1 ≠ x6 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x2 ≠ x6 → x3 ≠ x4 → x3 ≠ x5 → x3 ≠ x6 → x4 ≠ x5 → x4 ≠ x6 → x5 ≠ x6 → P {x0,x1} {x0,x2} {x3,x4} {x5,x6})
    (case23 : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x0 ≠ x6 → x0 ≠ x7 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x1 ≠ x6 → x1 ≠ x7 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x2 ≠ x6 → x2 ≠ x7 → x3 ≠ x4 → x3 ≠ x5 → x3 ≠ x6 → x3 ≠ x7 → x4 ≠ x5 → x4 ≠ x6 → x4 ≠ x7 → x5 ≠ x6 → x5 ≠ x7 → x6 ≠ x7 → P {x0,x1} {x2,x3} {x4,x5} {x6,x7})
    (A B C D : Finset ι) (ha : A.card = 2) (hb : B.card = 2)
    (hc : C.card = 2) (hd : D.card = 2) : P A B C D := by
  have flip0 (i j : ι) (B C D : Finset ι) : P {i,j} B C D → P {j,i} B C D := by
    rw [pair_comm i j]; exact id
  have flip1 (i j : ι) (A C D : Finset ι) : P A {i,j} C D → P A {j,i} C D := by
    rw [pair_comm i j]; exact id
  have flip2 (i j : ι) (A B D : Finset ι) : P A B {i,j} D → P A B {j,i} D := by
    rw [pair_comm i j]; exact id
  have flip3 (i j : ι) (A B C : Finset ι) : P A B C {i,j} → P A B C {j,i} := by
    rw [pair_comm i j]; exact id
  have s3_1 : ∀ (x0 x1 : ι), x0 ≠ x1 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x0,x1} {x0,x1} D := by
    intro x0 x1 h01 D hd
    refine addEdge2 x0 x1 (fun E => P {x0,x1} {x0,x1} {x0,x1} E) ?_ ?_ ?_ ?_ D hd
    · exact case1 x0 x1 h01
    · intro x2 h02 h12
      exact case2 x0 x1 x2 h01 h02 h12
    · intro x2 h02 h12
      exact flip2 _ _ _ _ _ (flip1 _ _ _ _ _ (flip0 _ _ _ _ _ (case2 x1 x0 x2 (Ne.symm h01) h12 h02)))
    · intro x2 x3 h02 h03 h12 h13 h23
      exact case3 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
  have s3_2 : ∀ (x0 x1 x2 : ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x0,x1} {x0,x2} D := by
    intro x0 x1 x2 h01 h02 h12 D hd
    refine addEdge3 x0 x1 x2 (fun E => P {x0,x1} {x0,x1} {x0,x2} E) ?_ ?_ ?_ ?_ ?_ ?_ ?_ D hd
    · exact cd _ _ _ _ (case2 x0 x1 x2 h01 h02 h12)
    · exact case4 x0 x1 x2 h01 h02 h12
    · exact case6 x0 x1 x2 h01 h02 h12
    · intro x3 h03 h13 h23
      exact case5 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    · intro x3 h03 h13 h23
      exact case7 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    · intro x3 h03 h13 h23
      exact case8 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    · intro x3 x4 h03 h04 h13 h14 h23 h24 h34
      exact case9 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  have s3_3 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x0,x1} {x2,x3} D := by
    intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd
    refine addEdge4 x0 x1 x2 x3 (fun E => P {x0,x1} {x0,x1} {x2,x3} E) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ D hd
    · exact cd _ _ _ _ (case3 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23)
    · exact cd _ _ _ _ (case8 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23)
    · exact cd _ _ _ _ (flip3 _ _ _ _ _ (case8 x0 x1 x3 x2 h01 h03 h02 h13 h12 (Ne.symm h23)))
    · exact cd _ _ _ _ (flip1 _ _ _ _ _ (flip0 _ _ _ _ _ (case8 x1 x0 x2 x3 (Ne.symm h01) h12 h13 h02 h03 h23)))
    · exact cd _ _ _ _ (flip3 _ _ _ _ _ (flip1 _ _ _ _ _ (flip0 _ _ _ _ _ (case8 x1 x0 x3 x2 (Ne.symm h01) h13 h12 h03 h02 (Ne.symm h23)))))
    · exact case10 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    · intro x4 h04 h14 h24 h34
      exact cd _ _ _ _ (case9 x0 x1 x4 x2 x3 h01 h04 h02 h03 h14 h12 h13 (Ne.symm h24) (Ne.symm h34) h23)
    · intro x4 h04 h14 h24 h34
      exact cd _ _ _ _ (flip1 _ _ _ _ _ (flip0 _ _ _ _ _ (case9 x1 x0 x4 x2 x3 (Ne.symm h01) h14 h12 h13 h04 h02 h03 (Ne.symm h24) (Ne.symm h34) h23)))
    · intro x4 h04 h14 h24 h34
      exact case11 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    · intro x4 h04 h14 h24 h34
      exact flip2 _ _ _ _ _ (case11 x0 x1 x3 x2 x4 h01 h03 h02 h04 h13 h12 h14 (Ne.symm h23) h34 h24)
    · intro x4 x5 h04 h05 h14 h15 h24 h25 h34 h35 h45
      exact case12 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  have s3_4 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x0,x2} {x0,x3} D := by
    intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd
    refine addEdge4 x0 x1 x2 x3 (fun E => P {x0,x1} {x0,x2} {x0,x3} E) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ D hd
    · exact cd _ _ _ _ (bc _ _ _ _ (case5 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23))
    · exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case5 x0 x2 x1 x3 h02 h01 h03 (Ne.symm h12) h23 h13)))
    · exact bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case5 x0 x3 x1 x2 h03 h01 h02 (Ne.symm h13) (Ne.symm h23) h12))))
    · exact case14 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    · exact bc _ _ _ _ (case14 x0 x1 x3 x2 h01 h03 h02 h13 h12 (Ne.symm h23))
    · exact ab _ _ _ _ (bc _ _ _ _ (case14 x0 x2 x3 x1 h02 h03 h01 h23 (Ne.symm h12) (Ne.symm h13)))
    · intro x4 h04 h14 h24 h34
      exact case13 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    · intro x4 h04 h14 h24 h34
      exact case15 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    · intro x4 h04 h14 h24 h34
      exact ab _ _ _ _ (case15 x0 x2 x1 x3 x4 h02 h01 h03 h04 (Ne.symm h12) h23 h24 h13 h14 h34)
    · intro x4 h04 h14 h24 h34
      exact bc _ _ _ _ (ab _ _ _ _ (case15 x0 x3 x1 x2 x4 h03 h01 h02 h04 (Ne.symm h13) (Ne.symm h23) h34 h12 h14 h24))
    · intro x4 x5 h04 h05 h14 h15 h24 h25 h34 h35 h45
      exact case16 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  have s3_5 : ∀ (x0 x1 x2 : ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x0,x2} {x1,x2} D := by
    intro x0 x1 x2 h01 h02 h12 D hd
    refine addEdge3 x0 x1 x2 (fun E => P {x0,x1} {x0,x2} {x1,x2} E) ?_ ?_ ?_ ?_ ?_ ?_ ?_ D hd
    · exact cd _ _ _ _ (bc _ _ _ _ (case6 x0 x1 x2 h01 h02 h12))
    · exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (flip3 _ _ _ _ _ (case6 x0 x2 x1 h02 h01 (Ne.symm h12)))))
    · exact bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (flip3 _ _ _ _ _ (flip2 _ _ _ _ _ (case6 x1 x2 x0 h12 (Ne.symm h01) (Ne.symm h02)))))))
    · intro x3 h03 h13 h23
      exact cd _ _ _ _ (case14 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23)
    · intro x3 h03 h13 h23
      exact bc _ _ _ _ (cd _ _ _ _ (flip0 _ _ _ _ _ (case14 x1 x0 x2 x3 (Ne.symm h01) h12 h13 h02 h03 h23)))
    · intro x3 h03 h13 h23
      exact ab _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (flip1 _ _ _ _ _ (flip0 _ _ _ _ _ (case14 x2 x0 x1 x3 (Ne.symm h02) (Ne.symm h12) h23 h01 h03 h13)))))
    · intro x3 x4 h03 h04 h13 h14 h23 h24 h34
      exact case17 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  have s3_6 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x0,x2} {x1,x3} D := by
    intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd
    refine addEdge4 x0 x1 x2 x3 (fun E => P {x0,x1} {x0,x2} {x1,x3} E) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ D hd
    · exact cd _ _ _ _ (bc _ _ _ _ (case7 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23))
    · exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case8 x0 x2 x1 x3 h02 h01 h03 (Ne.symm h12) h23 h13)))
    · exact cd _ _ _ _ (bc _ _ _ _ (case14 x0 x1 x3 x2 h01 h03 h02 h13 h12 (Ne.symm h23)))
    · exact cd _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (flip0 _ _ _ _ _ (case14 x1 x0 x2 x3 (Ne.symm h01) h12 h13 h02 h03 h23))))
    · exact bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (flip2 _ _ _ _ _ (case8 x1 x3 x0 x2 h13 (Ne.symm h01) h12 (Ne.symm h03) (Ne.symm h23) h02)))))
    · exact case18 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    · intro x4 h04 h14 h24 h34
      exact cd _ _ _ _ (case15 x0 x1 x2 x4 x3 h01 h02 h04 h03 h12 h14 h13 h24 h23 (Ne.symm h34))
    · intro x4 h04 h14 h24 h34
      exact bc _ _ _ _ (cd _ _ _ _ (flip0 _ _ _ _ _ (case15 x1 x0 x3 x4 x2 (Ne.symm h01) h13 h14 h12 h03 h04 h02 h34 (Ne.symm h23) (Ne.symm h24))))
    · intro x4 h04 h14 h24 h34
      exact case19 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    · intro x4 h04 h14 h24 h34
      exact bc _ _ _ _ (flip0 _ _ _ _ _ (case19 x1 x0 x3 x2 x4 (Ne.symm h01) h13 h12 h14 h03 h02 h04 (Ne.symm h23) h34 h24))
    · intro x4 x5 h04 h05 h14 h15 h24 h25 h34 h35 h45
      exact case20 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
  have s3_7 : ∀ (x0 x1 x2 x3 x4 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x0,x2} {x3,x4} D := by
    intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 D hd
    refine addEdge5 x0 x1 x2 x3 x4 (fun E => P {x0,x1} {x0,x2} {x3,x4} E) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ D hd
    · exact cd _ _ _ _ (bc _ _ _ _ (case9 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34))
    · exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case9 x0 x2 x1 x3 x4 h02 h01 h03 h04 (Ne.symm h12) h23 h24 h13 h14 h34)))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (case15 x0 x3 x1 x2 x4 h03 h01 h02 h04 (Ne.symm h13) (Ne.symm h23) h34 h12 h14 h24)))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (flip3 _ _ _ _ _ (case15 x0 x4 x1 x2 x3 h04 h01 h02 h03 (Ne.symm h14) (Ne.symm h24) (Ne.symm h34) h12 h13 h23))))
    · exact cd _ _ _ _ (case17 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34)
    · exact cd _ _ _ _ (bc _ _ _ _ (flip0 _ _ _ _ _ (case19 x1 x0 x3 x2 x4 (Ne.symm h01) h13 h12 h14 h03 h02 h04 (Ne.symm h23) h34 h24)))
    · exact cd _ _ _ _ (bc _ _ _ _ (flip3 _ _ _ _ _ (flip0 _ _ _ _ _ (case19 x1 x0 x4 x2 x3 (Ne.symm h01) h14 h12 h13 h04 h02 h03 (Ne.symm h24) (Ne.symm h34) h23))))
    · exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (flip0 _ _ _ _ _ (case19 x2 x0 x3 x1 x4 (Ne.symm h02) h23 (Ne.symm h12) h24 h03 h01 h04 (Ne.symm h13) h34 h14))))
    · exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (flip3 _ _ _ _ _ (flip0 _ _ _ _ _ (case19 x2 x0 x4 x1 x3 (Ne.symm h02) h24 (Ne.symm h12) h23 h04 h01 h03 (Ne.symm h14) (Ne.symm h34) h13)))))
    · exact bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case11 x3 x4 x0 x1 x2 h34 (Ne.symm h03) (Ne.symm h13) (Ne.symm h23) (Ne.symm h04) (Ne.symm h14) (Ne.symm h24) h01 h02 h12))))
    · intro x5 h05 h15 h25 h35 h45
      exact cd _ _ _ _ (case16 x0 x1 x2 x5 x3 x4 h01 h02 h05 h03 h04 h12 h15 h13 h14 h25 h23 h24 (Ne.symm h35) (Ne.symm h45) h34)
    · intro x5 h05 h15 h25 h35 h45
      exact cd _ _ _ _ (case20 x0 x1 x2 x5 x3 x4 h01 h02 h05 h03 h04 h12 h15 h13 h14 h25 h23 h24 (Ne.symm h35) (Ne.symm h45) h34)
    · intro x5 h05 h15 h25 h35 h45
      exact cd _ _ _ _ (ab _ _ _ _ (case20 x0 x2 x1 x5 x3 x4 h02 h01 h05 h03 h04 (Ne.symm h12) h25 h23 h24 h15 h13 h14 (Ne.symm h35) (Ne.symm h45) h34))
    · intro x5 h05 h15 h25 h35 h45
      exact case21 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    · intro x5 h05 h15 h25 h35 h45
      exact flip2 _ _ _ _ _ (case21 x0 x1 x2 x4 x3 x5 h01 h02 h04 h03 h05 h12 h14 h13 h15 h24 h23 h25 (Ne.symm h34) h45 h35)
    · intro x5 x6 h05 h06 h15 h16 h25 h26 h35 h36 h45 h46 h56
      exact case22 x0 x1 x2 x3 x4 x5 x6 h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
  have s3_8 : ∀ (x0 x1 x2 x3 x4 x5 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x0 ≠ x5 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 → x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → ∀ (D : Finset ι), D.card = 2 → P {x0,x1} {x2,x3} {x4,x5} D := by
    intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 D hd
    refine addEdge6 x0 x1 x2 x3 x4 x5 (fun E => P {x0,x1} {x2,x3} {x4,x5} E) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ D hd
    · exact cd _ _ _ _ (bc _ _ _ _ (case12 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (case20 x0 x2 x1 x3 x4 x5 h02 h01 h03 h04 h05 (Ne.symm h12) h23 h24 h25 h13 h14 h15 h34 h35 h45)))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (flip2 _ _ _ _ _ (case20 x0 x3 x1 x2 x4 x5 h03 h01 h02 h04 h05 (Ne.symm h13) (Ne.symm h23) h34 h35 h12 h14 h15 h24 h25 h45))))
    · exact cd _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (case20 x0 x4 x1 x5 x2 x3 h04 h01 h05 h02 h03 (Ne.symm h14) h45 (Ne.symm h24) (Ne.symm h34) h15 h12 h13 (Ne.symm h25) (Ne.symm h35) h23))))
    · exact cd _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (flip2 _ _ _ _ _ (case20 x0 x5 x1 x4 x2 x3 h05 h01 h04 h02 h03 (Ne.symm h15) (Ne.symm h45) (Ne.symm h25) (Ne.symm h35) h14 h12 h13 (Ne.symm h24) (Ne.symm h34) h23)))))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (flip1 _ _ _ _ _ (case20 x1 x2 x0 x3 x4 x5 h12 (Ne.symm h01) h13 h14 h15 (Ne.symm h02) h23 h24 h25 h03 h04 h05 h34 h35 h45))))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (flip2 _ _ _ _ _ (flip1 _ _ _ _ _ (case20 x1 x3 x0 x2 x4 x5 h13 (Ne.symm h01) h12 h14 h15 (Ne.symm h03) (Ne.symm h23) h34 h35 h02 h04 h05 h24 h25 h45)))))
    · exact cd _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (flip1 _ _ _ _ _ (case20 x1 x4 x0 x5 x2 x3 h14 (Ne.symm h01) h15 h12 h13 (Ne.symm h04) h45 (Ne.symm h24) (Ne.symm h34) h05 h02 h03 (Ne.symm h25) (Ne.symm h35) h23)))))
    · exact cd _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (flip2 _ _ _ _ _ (flip1 _ _ _ _ _ (case20 x1 x5 x0 x4 x2 x3 h15 (Ne.symm h01) h14 h12 h13 (Ne.symm h05) (Ne.symm h45) (Ne.symm h25) (Ne.symm h35) h04 h02 h03 (Ne.symm h24) (Ne.symm h34) h23))))))
    · exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case12 x2 x3 x0 x1 x4 x5 h23 (Ne.symm h02) (Ne.symm h12) h24 h25 (Ne.symm h03) (Ne.symm h13) h34 h35 h01 h04 h05 h14 h15 h45)))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (case20 x2 x4 x3 x5 x0 x1 h24 h23 h25 (Ne.symm h02) (Ne.symm h12) (Ne.symm h34) h45 (Ne.symm h04) (Ne.symm h14) h35 (Ne.symm h03) (Ne.symm h13) (Ne.symm h05) (Ne.symm h15) h01)))))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (flip2 _ _ _ _ _ (case20 x2 x5 x3 x4 x0 x1 h25 h23 h24 (Ne.symm h02) (Ne.symm h12) (Ne.symm h35) (Ne.symm h45) (Ne.symm h05) (Ne.symm h15) h34 (Ne.symm h03) (Ne.symm h13) (Ne.symm h04) (Ne.symm h14) h01))))))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (flip1 _ _ _ _ _ (case20 x3 x4 x2 x5 x0 x1 h34 (Ne.symm h23) h35 (Ne.symm h03) (Ne.symm h13) (Ne.symm h24) h45 (Ne.symm h04) (Ne.symm h14) h25 (Ne.symm h02) (Ne.symm h12) (Ne.symm h05) (Ne.symm h15) h01))))))
    · exact cd _ _ _ _ (bc _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (cd _ _ _ _ (flip2 _ _ _ _ _ (flip1 _ _ _ _ _ (case20 x3 x5 x2 x4 x0 x1 h35 (Ne.symm h23) h34 (Ne.symm h03) (Ne.symm h13) (Ne.symm h25) (Ne.symm h45) (Ne.symm h05) (Ne.symm h15) h24 (Ne.symm h02) (Ne.symm h12) (Ne.symm h04) (Ne.symm h14) h01)))))))
    · exact bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case12 x4 x5 x0 x1 x2 x3 h45 (Ne.symm h04) (Ne.symm h14) (Ne.symm h24) (Ne.symm h34) (Ne.symm h05) (Ne.symm h15) (Ne.symm h25) (Ne.symm h35) h01 h02 h03 h12 h13 h23))))
    · intro x6 h06 h16 h26 h36 h46 h56
      exact cd _ _ _ _ (bc _ _ _ _ (case22 x0 x1 x6 x2 x3 x4 x5 h01 h06 h02 h03 h04 h05 h16 h12 h13 h14 h15 (Ne.symm h26) (Ne.symm h36) (Ne.symm h46) (Ne.symm h56) h23 h24 h25 h34 h35 h45))
    · intro x6 h06 h16 h26 h36 h46 h56
      exact cd _ _ _ _ (bc _ _ _ _ (flip0 _ _ _ _ _ (case22 x1 x0 x6 x2 x3 x4 x5 (Ne.symm h01) h16 h12 h13 h14 h15 h06 h02 h03 h04 h05 (Ne.symm h26) (Ne.symm h36) (Ne.symm h46) (Ne.symm h56) h23 h24 h25 h34 h35 h45)))
    · intro x6 h06 h16 h26 h36 h46 h56
      exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case22 x2 x3 x6 x0 x1 x4 x5 h23 h26 (Ne.symm h02) (Ne.symm h12) h24 h25 h36 (Ne.symm h03) (Ne.symm h13) h34 h35 (Ne.symm h06) (Ne.symm h16) (Ne.symm h46) (Ne.symm h56) h01 h04 h05 h14 h15 h45)))
    · intro x6 h06 h16 h26 h36 h46 h56
      exact cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (flip0 _ _ _ _ _ (case22 x3 x2 x6 x0 x1 x4 x5 (Ne.symm h23) h36 (Ne.symm h03) (Ne.symm h13) h34 h35 h26 (Ne.symm h02) (Ne.symm h12) h24 h25 (Ne.symm h06) (Ne.symm h16) (Ne.symm h46) (Ne.symm h56) h01 h04 h05 h14 h15 h45))))
    · intro x6 h06 h16 h26 h36 h46 h56
      exact bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (case22 x4 x5 x6 x0 x1 x2 x3 h45 h46 (Ne.symm h04) (Ne.symm h14) (Ne.symm h24) (Ne.symm h34) h56 (Ne.symm h05) (Ne.symm h15) (Ne.symm h25) (Ne.symm h35) (Ne.symm h06) (Ne.symm h16) (Ne.symm h26) (Ne.symm h36) h01 h02 h03 h12 h13 h23))))
    · intro x6 h06 h16 h26 h36 h46 h56
      exact bc _ _ _ _ (cd _ _ _ _ (ab _ _ _ _ (bc _ _ _ _ (flip0 _ _ _ _ _ (case22 x5 x4 x6 x0 x1 x2 x3 (Ne.symm h45) h56 (Ne.symm h05) (Ne.symm h15) (Ne.symm h25) (Ne.symm h35) h46 (Ne.symm h04) (Ne.symm h14) (Ne.symm h24) (Ne.symm h34) (Ne.symm h06) (Ne.symm h16) (Ne.symm h26) (Ne.symm h36) h01 h02 h03 h12 h13 h23)))))
    · intro x6 x7 h06 h07 h16 h17 h26 h27 h36 h37 h46 h47 h56 h57 h67
      exact case23 x0 x1 x2 x3 x4 x5 x6 x7 h01 h02 h03 h04 h05 h06 h07 h12 h13 h14 h15 h16 h17 h23 h24 h25 h26 h27 h34 h35 h36 h37 h45 h46 h47 h56 h57 h67
  have s2_1 : ∀ (x0 x1 : ι), x0 ≠ x1 → ∀ (C D : Finset ι), C.card = 2 → D.card = 2 → P {x0,x1} {x0,x1} C D := by
    intro x0 x1 h01 C D hc hd
    refine addEdge2 x0 x1 (fun E => P {x0,x1} {x0,x1} E D) ?_ ?_ ?_ ?_ C hc
    · exact s3_1 x0 x1 h01 D hd
    · intro x2 h02 h12
      exact s3_2 x0 x1 x2 h01 h02 h12 D hd
    · intro x2 h02 h12
      exact flip1 _ _ _ _ _ (flip0 _ _ _ _ _ (s3_2 x1 x0 x2 (Ne.symm h01) h12 h02 D hd))
    · intro x2 x3 h02 h03 h12 h13 h23
      exact s3_3 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd
  have s2_2 : ∀ (x0 x1 x2 : ι), x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → ∀ (C D : Finset ι), C.card = 2 → D.card = 2 → P {x0,x1} {x0,x2} C D := by
    intro x0 x1 x2 h01 h02 h12 C D hc hd
    refine addEdge3 x0 x1 x2 (fun E => P {x0,x1} {x0,x2} E D) ?_ ?_ ?_ ?_ ?_ ?_ ?_ C hc
    · exact bc _ _ _ _ (s3_2 x0 x1 x2 h01 h02 h12 D hd)
    · exact ab _ _ _ _ (bc _ _ _ _ (s3_2 x0 x2 x1 h02 h01 (Ne.symm h12) D hd))
    · exact s3_5 x0 x1 x2 h01 h02 h12 D hd
    · intro x3 h03 h13 h23
      exact s3_4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd
    · intro x3 h03 h13 h23
      exact s3_6 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd
    · intro x3 h03 h13 h23
      exact ab _ _ _ _ (s3_6 x0 x2 x1 x3 h02 h01 h03 (Ne.symm h12) h23 h13 D hd)
    · intro x3 x4 h03 h04 h13 h14 h23 h24 h34
      exact s3_7 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 D hd
  have s2_3 : ∀ (x0 x1 x2 x3 : ι), x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → ∀ (C D : Finset ι), C.card = 2 → D.card = 2 → P {x0,x1} {x2,x3} C D := by
    intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 C D hc hd
    refine addEdge4 x0 x1 x2 x3 (fun E => P {x0,x1} {x2,x3} E D) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ C hc
    · exact bc _ _ _ _ (s3_3 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 D hd)
    · exact bc _ _ _ _ (ab _ _ _ _ (s3_6 x0 x2 x1 x3 h02 h01 h03 (Ne.symm h12) h23 h13 D hd))
    · exact bc _ _ _ _ (ab _ _ _ _ (flip2 _ _ _ _ _ (s3_6 x0 x3 x1 x2 h03 h01 h02 (Ne.symm h13) (Ne.symm h23) h12 D hd)))
    · exact bc _ _ _ _ (ab _ _ _ _ (flip1 _ _ _ _ _ (s3_6 x1 x2 x0 x3 h12 (Ne.symm h01) h13 (Ne.symm h02) h23 h03 D hd)))
    · exact bc _ _ _ _ (ab _ _ _ _ (flip2 _ _ _ _ _ (flip1 _ _ _ _ _ (s3_6 x1 x3 x0 x2 h13 (Ne.symm h01) h12 (Ne.symm h03) (Ne.symm h23) h02 D hd))))
    · exact ab _ _ _ _ (bc _ _ _ _ (s3_3 x2 x3 x0 x1 h23 (Ne.symm h02) (Ne.symm h12) (Ne.symm h03) (Ne.symm h13) h01 D hd))
    · intro x4 h04 h14 h24 h34
      exact bc _ _ _ _ (s3_7 x0 x1 x4 x2 x3 h01 h04 h02 h03 h14 h12 h13 (Ne.symm h24) (Ne.symm h34) h23 D hd)
    · intro x4 h04 h14 h24 h34
      exact bc _ _ _ _ (flip0 _ _ _ _ _ (s3_7 x1 x0 x4 x2 x3 (Ne.symm h01) h14 h12 h13 h04 h02 h03 (Ne.symm h24) (Ne.symm h34) h23 D hd))
    · intro x4 h04 h14 h24 h34
      exact ab _ _ _ _ (bc _ _ _ _ (s3_7 x2 x3 x4 x0 x1 h23 h24 (Ne.symm h02) (Ne.symm h12) h34 (Ne.symm h03) (Ne.symm h13) (Ne.symm h04) (Ne.symm h14) h01 D hd))
    · intro x4 h04 h14 h24 h34
      exact ab _ _ _ _ (bc _ _ _ _ (flip0 _ _ _ _ _ (s3_7 x3 x2 x4 x0 x1 (Ne.symm h23) h34 (Ne.symm h03) (Ne.symm h13) h24 (Ne.symm h02) (Ne.symm h12) (Ne.symm h04) (Ne.symm h14) h01 D hd)))
    · intro x4 x5 h04 h05 h14 h15 h24 h25 h34 h35 h45
      exact s3_8 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 D hd
  have s1_1 : ∀ (x0 x1 : ι), x0 ≠ x1 → ∀ (B C D : Finset ι), B.card = 2 → C.card = 2 → D.card = 2 → P {x0,x1} B C D := by
    intro x0 x1 h01 B C D hb hc hd
    refine addEdge2 x0 x1 (fun E => P {x0,x1} E C D) ?_ ?_ ?_ ?_ B hb
    · exact s2_1 x0 x1 h01 C D hc hd
    · intro x2 h02 h12
      exact s2_2 x0 x1 x2 h01 h02 h12 C D hc hd
    · intro x2 h02 h12
      exact flip0 _ _ _ _ _ (s2_2 x1 x0 x2 (Ne.symm h01) h12 h02 C D hc hd)
    · intro x2 x3 h02 h03 h12 h13 h23
      exact s2_3 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23 C D hc hd
  obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp ha
  exact s1_1 i j ij B C D hb hc hd

end MOnine

/-!
# Two explicit optimizers for the pair to triangle transition

Brendan McKay's question, https://mathoverflow.net/questions/506044,
formalized by @SantaDemolisher, R4 by @samuelmichelich, R4.H1.R1 by
@a458312 and subsequent reductions by @JinhyeokYun.

We fix the incidence labels of the eight-point kernel. The lower chart
extends beyond the given strip. There one may select the better of the
pair and a normalized triangle, including a tie. On the upper chart the
triangle on its own suffices. Both statements give a certificate on
a unit square of real parameters. The triangle has a strictly positive
interior weight, with no assumptions about the size of the optimality gap.


The integer encoding for the representatives fixes the first edge {0,1}.
The leading digit counts vertices in excess of two. The remaining six
digits in reverse order specify the two endpoints of each of the next
three edges. A common injection preserves all their incidences.
-/

namespace OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
open Finset (univ range)
open scoped Classical
open Set (Icc)
open Fin (ofNat)
open Classical (propDecidable)

lemma inject_2 (x0 x1 : Fin 8) (h01 : x0 ≠ x1) :
    Function.Injective (![x0,x1] : Fin 2 → Fin 8) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)

lemma inject_3 (x0 x1 x2 : Fin 8) (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2) :
    Function.Injective (![x0,x1,x2] : Fin 3 → Fin 8) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)

lemma inject_4 (x0 x1 x2 x3 : Fin 8) (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3) :
    Function.Injective (![x0,x1,x2,x3] : Fin 4 → Fin 8) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)

lemma inject_5 (x0 x1 x2 x3 x4 : Fin 8) (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h04 : x0 ≠ x4) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4) :
    Function.Injective (![x0,x1,x2,x3,x4] : Fin 5 → Fin 8) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)

lemma inject_6 (x0 x1 x2 x3 x4 x5 : Fin 8) (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h04 : x0 ≠ x4) (h05 : x0 ≠ x5) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5) (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h25 : x2 ≠ x5) (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h45 : x4 ≠ x5) :
    Function.Injective (![x0,x1,x2,x3,x4,x5] : Fin 6 → Fin 8) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)

lemma inject_7 (x0 x1 x2 x3 x4 x5 x6 : Fin 8) (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h04 : x0 ≠ x4) (h05 : x0 ≠ x5) (h06 : x0 ≠ x6) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5) (h16 : x1 ≠ x6) (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h25 : x2 ≠ x5) (h26 : x2 ≠ x6) (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h36 : x3 ≠ x6) (h45 : x4 ≠ x5) (h46 : x4 ≠ x6) (h56 : x5 ≠ x6) :
    Function.Injective (![x0,x1,x2,x3,x4,x5,x6] : Fin 7 → Fin 8) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)

lemma inject_8 (x0 x1 x2 x3 x4 x5 x6 x7 : Fin 8) (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h04 : x0 ≠ x4) (h05 : x0 ≠ x5) (h06 : x0 ≠ x6) (h07 : x0 ≠ x7) (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5) (h16 : x1 ≠ x6) (h17 : x1 ≠ x7) (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h25 : x2 ≠ x5) (h26 : x2 ≠ x6) (h27 : x2 ≠ x7) (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h36 : x3 ≠ x6) (h37 : x3 ≠ x7) (h45 : x4 ≠ x5) (h46 : x4 ≠ x6) (h47 : x4 ≠ x7) (h56 : x5 ≠ x6) (h57 : x5 ≠ x7) (h67 : x6 ≠ x7) :
    Function.Injective (![x0,x1,x2,x3,x4,x5,x6,x7] : Fin 8 → Fin 8) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; grind)

set_option maxHeartbeats 1500000 in
lemma patterns (D : Finset (Fin 8) → Finset (Fin 8) → Finset (Fin 8) → Finset (Fin 8) → ℝ)
    (h : let F := Finset (Fin 8)
        (∀ a b c d, D b a c d=D a b c d ∧ D c d a b=D a b c d ∧ D a b d c=D a b c d) ∧
        ∀ n ∈ ([101010,1201010,2321010,1202010,2302010,1212010,2312010,2322010,3432010,2323210,3423210,4543210,3403020,2213020,3413020,4543020,3432120,2323120,3423120,4543120,4534320,5654320,6765432] : List ℕ),
          ∀ f : Fin (n/1000000+2) ↪ Fin 8,
          let e (i : ℕ) : F := {f (ofNat _ (n/10^i%10)),f (ofNat _ (n/10^(i+1)%10))}
          let a : F := {f 0,f 1}
          D a (e 0) (e 2) (e 4)+D a (e 2) (e 0) (e 4)+D a (e 4) (e 0) (e 2)=0) :
    ∀ a b c d : Finset (Fin 8), a.card=2 → b.card=2 → c.card=2 → d.card=2 →
      D a b c d + D a c b d + D a d b c = 0 := by
  obtain ⟨hs,hp⟩ := h
  let P (a b c d : Finset (Fin 8)) := D a b c d + D a c b d + D a d b c = 0
  refine MOnine.classify P ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b c d
    unfold P
    rw [(hs a b c d).1,(hs a d b c).2.1,(hs a c b d).2.1]
    intro e
    linarith only [e]
  · intro a b c d
    unfold P
    rw [(hs a d b c).2.2]
    intro e
    linarith only [e]
  · intro a b c d
    unfold P
    rw [(hs a b c d).2.2]
    intro e
    linarith only [e]
  · intro x0 x1 h01
    let f : Fin 2 ↪ Fin 8 := ⟨![x0,x1],inject_2 x0 x1 h01⟩
    exact hp 101010 (by decide) f
  · intro x0 x1 x2 h01 h02 h12
    let f : Fin 3 ↪ Fin 8 := ⟨![x0,x1,x2],inject_3 x0 x1 x2 h01 h02 h12⟩
    exact hp 1201010 (by decide) f
  · intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let f : Fin 4 ↪ Fin 8 := ⟨![x0,x1,x2,x3],inject_4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23⟩
    exact hp 2321010 (by decide) f
  · intro x0 x1 x2 h01 h02 h12
    let f : Fin 3 ↪ Fin 8 := ⟨![x0,x1,x2],inject_3 x0 x1 x2 h01 h02 h12⟩
    exact hp 1202010 (by decide) f
  · intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let f : Fin 4 ↪ Fin 8 := ⟨![x0,x1,x2,x3],inject_4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23⟩
    exact hp 2302010 (by decide) f
  · intro x0 x1 x2 h01 h02 h12
    let f : Fin 3 ↪ Fin 8 := ⟨![x0,x1,x2],inject_3 x0 x1 x2 h01 h02 h12⟩
    exact hp 1212010 (by decide) f
  · intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let f : Fin 4 ↪ Fin 8 := ⟨![x0,x1,x2,x3],inject_4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23⟩
    exact hp 2312010 (by decide) f
  · intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let f : Fin 4 ↪ Fin 8 := ⟨![x0,x1,x2,x3],inject_4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23⟩
    exact hp 2322010 (by decide) f
  · intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    let f : Fin 5 ↪ Fin 8 := ⟨![x0,x1,x2,x3,x4],inject_5 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34⟩
    exact hp 3432010 (by decide) f
  · intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let f : Fin 4 ↪ Fin 8 := ⟨![x0,x1,x2,x3],inject_4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23⟩
    exact hp 2323210 (by decide) f
  · intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    let f : Fin 5 ↪ Fin 8 := ⟨![x0,x1,x2,x3,x4],inject_5 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34⟩
    exact hp 3423210 (by decide) f
  · intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    let f : Fin 6 ↪ Fin 8 := ⟨![x0,x1,x2,x3,x4,x5],inject_6 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45⟩
    exact hp 4543210 (by decide) f
  · intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    let f : Fin 5 ↪ Fin 8 := ⟨![x0,x1,x2,x3,x4],inject_5 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34⟩
    exact hp 3403020 (by decide) f
  · intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let f : Fin 4 ↪ Fin 8 := ⟨![x0,x1,x2,x3],inject_4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23⟩
    exact hp 2213020 (by decide) f
  · intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    let f : Fin 5 ↪ Fin 8 := ⟨![x0,x1,x2,x3,x4],inject_5 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34⟩
    exact hp 3413020 (by decide) f
  · intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    let f : Fin 6 ↪ Fin 8 := ⟨![x0,x1,x2,x3,x4,x5],inject_6 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45⟩
    exact hp 4543020 (by decide) f
  · intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    let f : Fin 5 ↪ Fin 8 := ⟨![x0,x1,x2,x3,x4],inject_5 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34⟩
    exact hp 3432120 (by decide) f
  · intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let f : Fin 4 ↪ Fin 8 := ⟨![x0,x1,x2,x3],inject_4 x0 x1 x2 x3 h01 h02 h03 h12 h13 h23⟩
    exact hp 2323120 (by decide) f
  · intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    let f : Fin 5 ↪ Fin 8 := ⟨![x0,x1,x2,x3,x4],inject_5 x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34⟩
    exact hp 3423120 (by decide) f
  · intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    let f : Fin 6 ↪ Fin 8 := ⟨![x0,x1,x2,x3,x4,x5],inject_6 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45⟩
    exact hp 4543120 (by decide) f
  · intro x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
    let f : Fin 6 ↪ Fin 8 := ⟨![x0,x1,x2,x3,x4,x5],inject_6 x0 x1 x2 x3 x4 x5 h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45⟩
    exact hp 4534320 (by decide) f
  · intro x0 x1 x2 x3 x4 x5 x6 h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
    let f : Fin 7 ↪ Fin 8 := ⟨![x0,x1,x2,x3,x4,x5,x6],inject_7 x0 x1 x2 x3 x4 x5 x6 h01 h02 h03 h04 h05 h06 h12 h13 h14 h15 h16 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56⟩
    exact hp 5654320 (by decide) f
  · intro x0 x1 x2 x3 x4 x5 x6 x7 h01 h02 h03 h04 h05 h06 h07 h12 h13 h14 h15 h16 h17 h23 h24 h25 h26 h27 h34 h35 h36 h37 h45 h46 h47 h56 h57 h67
    let f : Fin 8 ↪ Fin 8 := ⟨![x0,x1,x2,x3,x4,x5,x6,x7],inject_8 x0 x1 x2 x3 x4 x5 x6 x7 h01 h02 h03 h04 h05 h06 h07 h12 h13 h14 h15 h16 h17 h23 h24 h25 h26 h27 h34 h35 h36 h37 h45 h46 h47 h56 h57 h67⟩
    exact hp 6765432 (by decide) f

def H1 : Prop :=
  ∀ x y:ℝ, x∈ Icc 0 1 → y∈ Icc 0 1 →
  let h:=y*(7/125)
  let p:=106/1000+x/50-h/4
  ∃ B C:ℝ,
  let f (i:ℕ):= (i.choose 2:ℝ)*1+i*(p+h)*B+(p+h)*(p+2*h)*C
  let m (j:ℕ):= (1-p)*(1-p-h)*(1-p-2*h)/((p+h)*(p+2*h))*(f 0)^j+
    3*(1-p)*(1-p-h)/(p+h)*(f 1)^j+3*(1-p)*(f 2)^j+p*(f 3)^j
  0 < m 2 ∧ 0 < 1+2*h*B+2*h^2*C ∧
  let L:=max 1 (m 4/(m 2)^2)
  let I (r d a b:ℕ):Fin 6 :=
    match r,d,min a b,max a b with
    | 0,2,_,_ =>0 | 0,3,_,_ =>1 | 0,_,_,_ =>2
    | 1,2,_,_ =>0 | 1,3,0,_ =>1 | 1,3,_,_ =>2 | 1,_,_,_ =>3
    | 2,2,_,_ =>0 | 2,3,1,2 =>1 | 2,3,1,_ =>2 | 2,3,_,_ =>3 | 2,_,0,_ =>4 | 2,_,_,_ =>5
    | 3,3,3,5 =>0 | 3,3,3,_ =>1 | 3,3,_,_ =>2 | 3,_,1,_ =>3 | 3,_,2,_ =>4 | 3,_,_,_ =>5
    | _,_,3,_ =>0 | _,_,5,_ =>1 | _,_,_,_ =>2
  let V:=Fin 8
  let F:=Finset V
  let M (r:ℕ) (A:F) (s:Fin r → V):ℕ:=∑ i, if s i ∈ A then 2^i.val else 0
  let J (r:ℕ) (A B:F) (s:Fin r → V):= I r (A∪B).card (M r A s) (M r B s)
  let S (r:ℕ) (E:F):= univ.filter fun s:Fin r → V => Function.Injective s ∧ ∀ i, s i ∈ E
  let K (r:ℕ) (s t:Fin r → V):=
    @ite ℝ (∀ i j, i≠j → Disjoint ({s i,t i}:F) {s j,t j}) (propDecidable _)
      (let j:=(univ.filter fun i => s i=t i).card
       (-h)^(r-j)*∏ i ∈ range j, (1+((3:ℝ)-2*r+i)*h)) 0
  let q (r:ℕ):= ∏ i ∈ range (r-2), (p-i*h)/(1-i*h)
  ∃ H:ℕ→Fin 6→Fin 6→ℝ,
  (∀ r, r<5 → ∀ z:Fin 6 → ℝ, 0 ≤ ∑ i,∑ j, H r i j*z i*z j) ∧
  let D (a b c d:F):= L*q (a∪b).card*q (c∪d).card-q ((a∪b)∪(c∪d)).card-
    ∑ r ∈ range 5,∑ s ∈ S r (a∪b),∑ t ∈ S r (c∪d), H r (J r a b s) (J r c d t)*K r s t
  (∀ a b c d, D b a c d=D a b c d ∧ D c d a b=D a b c d ∧ D a b d c=D a b c d) ∧
  ∀ n ∈ ([101010,1201010,2321010,1202010,2302010,1212010,2312010,2322010,3432010,2323210,3423210,4543210,3403020,2213020,3413020,4543020,3432120,2323120,3423120,4543120,4534320,5654320,6765432]:List ℕ),
    ∀ f:Fin (n/1000000+2)↪Fin 8,
    let e (i:ℕ):F:={f (ofNat _ (n/10^i%10)),f (ofNat _ (n/10^(i+1)%10))}
    let a:F:={f 0,f 1}
    D a (e 0) (e 2) (e 4)+D a (e 2) (e 0) (e 4)+D a (e 4) (e 0) (e 2)=0

def H2 : Prop :=
  ∀ x y:ℝ, x∈ Icc 0 1 → y∈ Icc 0 1 →
  let h:=y/12
  let p:=(126/1000-h/4)*(1-x)+x/6
  ∃ B C:ℝ,
  let f (i:ℕ):= (i.choose 2:ℝ)*1+i*(p+h)*B+(p+h)*(p+2*h)*C
  let m (j:ℕ):= (1-p)*(1-p-h)*(1-p-2*h)/((p+h)*(p+2*h))*(f 0)^j+
    3*(1-p)*(1-p-h)/(p+h)*(f 1)^j+3*(1-p)*(f 2)^j+p*(f 3)^j
  0 < m 2 ∧ 0 < 1+2*h*B+2*h^2*C ∧
  let L:=m 4/(m 2)^2
  let I (r d a b:ℕ):Fin 6 :=
    match r,d,min a b,max a b with
    | 0,2,_,_ =>0 | 0,3,_,_ =>1 | 0,_,_,_ =>2
    | 1,2,_,_ =>0 | 1,3,0,_ =>1 | 1,3,_,_ =>2 | 1,_,_,_ =>3
    | 2,2,_,_ =>0 | 2,3,1,2 =>1 | 2,3,1,_ =>2 | 2,3,_,_ =>3 | 2,_,0,_ =>4 | 2,_,_,_ =>5
    | 3,3,3,5 =>0 | 3,3,3,_ =>1 | 3,3,_,_ =>2 | 3,_,1,_ =>3 | 3,_,2,_ =>4 | 3,_,_,_ =>5
    | _,_,3,_ =>0 | _,_,5,_ =>1 | _,_,_,_ =>2
  let V:=Fin 8
  let F:=Finset V
  let M (r:ℕ) (A:F) (s:Fin r → V):ℕ:=∑ i, if s i ∈ A then 2^i.val else 0
  let J (r:ℕ) (A B:F) (s:Fin r → V):= I r (A∪B).card (M r A s) (M r B s)
  let S (r:ℕ) (E:F):= univ.filter fun s:Fin r → V => Function.Injective s ∧ ∀ i, s i ∈ E
  let K (r:ℕ) (s t:Fin r → V):=
    @ite ℝ (∀ i j, i≠j → Disjoint ({s i,t i}:F) {s j,t j}) (propDecidable _)
      (let j:=(univ.filter fun i => s i=t i).card
       (-h)^(r-j)*∏ i ∈ range j, (1+((3:ℝ)-2*r+i)*h)) 0
  let q (r:ℕ):= ∏ i ∈ range (r-2), (p-i*h)/(1-i*h)
  ∃ H:ℕ→Fin 6→Fin 6→ℝ,
  (∀ r, r<5 → ∀ z:Fin 6 → ℝ, 0 ≤ ∑ i,∑ j, H r i j*z i*z j) ∧
  let D (a b c d:F):= L*q (a∪b).card*q (c∪d).card-q ((a∪b)∪(c∪d)).card-
    ∑ r ∈ range 5,∑ s ∈ S r (a∪b),∑ t ∈ S r (c∪d), H r (J r a b s) (J r c d t)*K r s t
  (∀ a b c d, D b a c d=D a b c d ∧ D c d a b=D a b c d ∧ D a b d c=D a b c d) ∧
  ∀ n ∈ ([101010,1201010,2321010,1202010,2302010,1212010,2312010,2322010,3432010,2323210,3423210,4543210,3403020,2213020,3413020,4543020,3432120,2323120,3423120,4543120,4534320,5654320,6765432]:List ℕ),
    ∀ f:Fin (n/1000000+2)↪Fin 8,
    let e (i:ℕ):F:={f (ofNat _ (n/10^i%10)),f (ofNat _ (n/10^(i+1)%10))}
    let a:F:={f 0,f 1}
    D a (e 0) (e 2) (e 4)+D a (e 2) (e 0) (e 4)+D a (e 4) (e 0) (e 2)=0

theorem main : H1 → H2 → OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro lower upper
  let I (r d a b : ℕ) : Fin 6 :=
    match r,d,min a b,max a b with
    | 0,2,_,_ => 0
    | 0,3,_,_ => 1
    | 0,_,_,_ => 2
    | 1,2,_,_ => 0
    | 1,3,0,_ => 1
    | 1,3,_,_ => 2
    | 1,_,_,_ => 3
    | 2,2,_,_ => 0
    | 2,3,1,2 => 1
    | 2,3,1,_ => 2
    | 2,3,_,_ => 3
    | 2,_,0,_ => 4
    | 2,_,_,_ => 5
    | 3,3,3,5 => 0
    | 3,3,3,_ => 1
    | 3,3,_,_ => 2
    | 3,_,1,_ => 3
    | 3,_,2,_ => 4
    | 3,_,_,_ => 5
    | _,_,3,_ => 0
    | _,_,5,_ => 1
    | _,_,_,_ => 2
  refine ⟨I, ?_⟩
  intro F weight masks role slots K q cert0 tri profile p h hh hu hp hp' hp''
  by_cases hc : 126/1000-h/4 ≤ p
  · have hz : 0 < 1/6-(126/1000-h/4) := by linarith
    let x := (p-(126/1000-h/4))/(1/6-(126/1000-h/4))
    have hx : x ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hc) hz.le,(div_le_one hz).mpr (by linarith)⟩
    let y := 12*h
    have hy : y ∈ Icc (0:ℝ) 1 := by unfold y; constructor <;> linarith
    have h1 : h = y/12 := by unfold y; ring
    have p1 : p = (126/1000-y/12/4)*(1-x)+x/6 := by
      rw [← h1]
      have he : x * (1/6-(126/1000-h/4)) = p-(126/1000-h/4) :=
        div_mul_cancel₀ _ hz.ne'
      linarith only [he]
    obtain ⟨B,C,hm,_,H,hpos,hs⟩ := upper x y hx hy
    rw [p1,h1]
    exact ⟨_, Or.inr ⟨B,C,hm,rfl⟩, H,hpos,patterns _ hs⟩
  · let x := 50*(p-106/1000+h/4)
    let y := 125*h/7
    have hx : x ∈ Icc (0:ℝ) 1 := by unfold x; constructor <;> linarith
    have hy : y ∈ Icc (0:ℝ) 1 := by unfold y; constructor <;> linarith
    have h1 : h = y*(7/125) := by unfold y; ring
    have p1 : p = 106/1000+x/50-y*(7/125)/4 := by unfold x y; ring
    obtain ⟨B,C,hm,_,H,hpos,hs⟩ := lower x y hx hy
    rw [p1,h1]
    refine ⟨_,?_,H,hpos,patterns _ hs⟩
    apply Or.imp_right (fun e => ⟨B,C,hm,e⟩)
    exact max_choice _ _

end OMA.R_mo_506044_R4_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
