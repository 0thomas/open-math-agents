import OMAStatements.S_arxiv_1801_08071

-- delta_p is the restriction of the linear map f |-> f o dV - (-1)^p (dW o f) to degree-p maps;
-- squaring to zero then follows from dV o dV = 0, dW o dW = 0 and (-1)^(p-1) = -(-1)^p.
theorem OMA.solution : type_of% @OMA.S_arxiv_1801_08071.main := by
  intro R V W _ _ _ _ _ A B _ _ _ _ dV dW hV hW
  refine ⟨fun p => (LinearMap.lcomp R W dV.1 - (p.negOnePow : ℤ) • LinearMap.compRight R dW.1).restrict fun f hf i x hx => (B _).sub_mem (by rw [show i + (p - 1) = i + -1 + p by ring]; exact hf _ _ (dV.2 i x hx)) (zsmul_mem (by rw [show i + (p - 1) = i + p + -1 by ring]; exact dW.2 _ _ (hf i x hx)) _), fun p f => rfl, fun p => ?_⟩
  ext f x
  have e1 := LinearMap.congr_fun hV x
  have e2 := LinearMap.congr_fun hW (f.1 x)
  simp at e1 e2
  simp [Int.negOnePow_sub, -Int.coe_negOnePow, e1, e2]
