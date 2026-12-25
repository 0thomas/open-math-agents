import OMAStatements.S_arxiv_2105_11704

open OMA.S_arxiv_2105_11704

namespace OMA.P_arxiv_2105_11704

def coneMonoid : AddSubmonoid (ℤ × ℤ × ℤ) where
  carrier := conePoints
  zero_mem' := by
    change (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 2 * 0 ∧ (0 : ℤ) ≤ 2 * 0
    omega
  add_mem' := by
    rintro ⟨x, y, z⟩ ⟨a, b, c⟩ hx ha
    change 0 ≤ x ∧ x ≤ 2 * y ∧ y ≤ 2 * z at hx
    change 0 ≤ a ∧ a ≤ 2 * b ∧ b ≤ 2 * c at ha
    change 0 ≤ x + a ∧ x + a ≤ 2 * (y + b) ∧ y + b ≤ 2 * (z + c)
    omega

theorem basis_height {v : ℤ × ℤ × ℤ} (hv : v ∈ hilbertBasis) :
    v ∈ conePoints ∧ v.2.2 = 1 := by
  simp only [hilbertBasis, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [conePoints]

theorem height_one_basis (x y : ℤ) (hx : 0 ≤ x) (hxy : x ≤ 2 * y)
    (hy : y ≤ 2) : (x, y, 1) ∈ hilbertBasis := by
  have hy0 : 0 ≤ y := by omega
  have hx4 : x ≤ 4 := by omega
  interval_cases y <;> interval_cases x <;> simp [hilbertBasis] at *

theorem generated (n : ℕ) (x y z : ℤ) (hn : z.toNat = n)
    (hx : 0 ≤ x) (hxy : x ≤ 2 * y) (hyz : y ≤ 2 * z) :
    (x, y, z) ∈ AddSubmonoid.closure hilbertBasis := by
  induction n generalizing x y z with
  | zero =>
    have h : (x, y, z) = 0 := by
      have hz : z = 0 := by omega
      have hy : y = 0 := by omega
      have hx0 : x = 0 := by omega
      subst x y z
      rfl
    rw [h]
    exact zero_mem _
  | succ n ih =>
    let b := min y 2
    let a := min x (2 * b)
    have hb : b = y ∨ b = 2 := by
      rcases le_total y 2 with h | h
      · exact Or.inl (min_eq_left h)
      · exact Or.inr (min_eq_right h)
    have ha : a = x ∨ a = 2 * b := by
      rcases le_total x (2 * b) with h | h
      · exact Or.inl (min_eq_left h)
      · exact Or.inr (min_eq_right h)
    have hby : b ≤ y := min_le_left _ _
    have hb2 : b ≤ 2 := min_le_right _ _
    have hax : a ≤ x := min_le_left _ _
    have hab : a ≤ 2 * b := min_le_right _ _
    have hgen : (a, b, 1) ∈ AddSubmonoid.closure hilbertBasis :=
      AddSubmonoid.subset_closure (height_one_basis a b (by omega) hab hb2)
    have hrest : (x - a, y - b, z - 1) ∈ AddSubmonoid.closure hilbertBasis :=
      ih (x - a) (y - b) (z - 1) (by omega) (by omega) (by omega) (by omega)
    have heq : (a, b, 1) + (x - a, y - b, z - 1) = (x, y, z) := by
      change (a + (x - a), b + (y - b), 1 + (z - 1)) = (x, y, z)
      simp
    rw [← heq]
    exact add_mem hgen hrest

theorem zero_at_height_zero {v : ℤ × ℤ × ℤ}
    (hv : v ∈ conePoints) (hz : v.2.2 = 0) : v = 0 := by
  rcases v with ⟨x, y, z⟩
  change 0 ≤ x ∧ x ≤ 2 * y ∧ y ≤ 2 * z at hv
  change z = 0 at hz
  have hx : x = 0 := by omega
  have hy : y = 0 := by omega
  subst x y z
  rfl

theorem height_nonneg {v : ℤ × ℤ × ℤ} (hv : v ∈ conePoints) :
    0 ≤ v.2.2 := by
  change 0 ≤ v.1 ∧ v.1 ≤ 2 * v.2.1 ∧ v.2.1 ≤ 2 * v.2.2 at hv
  omega

end OMA.P_arxiv_2105_11704

open OMA.P_arxiv_2105_11704

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_11704.main := by
  constructor
  · apply Set.Subset.antisymm
    · exact (AddSubmonoid.closure_le (S := coneMonoid)).mpr (fun _ hv => (basis_height hv).1)
    · rintro ⟨x, y, z⟩ hv
      change 0 ≤ x ∧ x ≤ 2 * y ∧ y ≤ 2 * z at hv
      exact generated z.toNat x y z rfl hv.1 hv.2.1 hv.2.2
  · intro S hS hclosure v hv
    have hvS : v ∈ AddSubmonoid.closure S := by
      change v ∈ (AddSubmonoid.closure S : Set (ℤ × ℤ × ℤ))
      rw [hclosure]
      exact (basis_height hv).1
    have hclosed : AddSubmonoid.closure S ≤ coneMonoid :=
      AddSubmonoid.closure_le.mpr hS
    have hheight : v.2.2 = 1 → v ∈ S := by
      refine AddSubmonoid.closure_induction
        (motive := fun w _ => w.2.2 = 1 → w ∈ S) ?_ ?_ ?_ hvS
      · exact fun _ hw _ => hw
      · intro h
        change (0 : ℤ) = 1 at h
        omega
      · intro u w hu hw ihu ihw h
        change u.2.2 + w.2.2 = 1 at h
        have huc : u ∈ conePoints := hclosed hu
        have hwc : w ∈ conePoints := hclosed hw
        have hu0 := height_nonneg huc
        have hw0 := height_nonneg hwc
        by_cases hz : u.2.2 = 0
        · have he := zero_at_height_zero huc hz
          rw [he, zero_add]
          exact ihw (by omega)
        · have he := zero_at_height_zero hwc (by omega)
          rw [he, add_zero]
          exact ihu (by omega)
    exact hheight (basis_height hv).2
