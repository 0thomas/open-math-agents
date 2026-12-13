import OMAReductions.R_Erdos588_erdos_588_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos588_erdos_588_R1_H1_R1_H2_R1.H2 := by
  intro x y z hxy a b u v w hab hz h
  have hs := congrArg Prod.snd h
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one] at hs
  have hp := congrArg Prod.fst h
  simp only [Prod.fst_add, Prod.smul_fst] at hp
  rw [← hz, smul_add, smul_smul, smul_smul] at hp
  have hsum : (w : ℝ) * a + (w : ℝ) * b = (u : ℝ) + v := by
    rw [← mul_add, hab, mul_one, hs]
  have hd : ((w : ℝ) * a - u) • (x - y) = 0 := by
    have he : (w : ℝ) * a - u = (v : ℝ) - (w : ℝ) * b := by linarith only [hsum]
    rw [smul_sub, sub_eq_zero, sub_smul, he, sub_smul]
    rw [sub_eq_iff_eq_add, add_comm, ← add_sub_assoc, hp, add_sub_cancel_right]
  have ha := (smul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr hxy)
  constructor <;> apply Units.ext <;> simp only [Units.val_div_eq_div_val] <;>
    apply (eq_div_iff w.ne_zero).2 <;> nlinarith only [ha, hsum]
