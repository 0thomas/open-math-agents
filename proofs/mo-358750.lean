import OMAStatements.S_mo_358750

open OMA.S_mo_358750

theorem OMA.solution : type_of% @OMA.S_mo_358750.main := by
  intro R _ X Y Z hx hy hz hxy hyz hzx a b c S _ ev ha hb hc
  have h : X (curv Y Z b c) + Y (curv Z X c a) + Z (curv X Y a b) =
      (curv Y Z b c * a - a * curv Y Z b c) +
      (curv Z X c a * b - b * curv Z X c a) +
      (curv X Y a b * c - c * curv X Y a b) := by
    simp only [curv,map_add,map_sub,hx,hy,hz,hxy c,hyz a,hzx b]
    noncomm_ring
  rw [h]
  simp [ha,hb,hc]
