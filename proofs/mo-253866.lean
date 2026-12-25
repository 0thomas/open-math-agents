import OMAStatements.S_mo_253866

theorem OMA.solution : type_of% @OMA.S_mo_253866.main := by
  intro R G _ _ ρ End Z
  have h (f : End) (x : R) : f.val x = x * f.val 1 := by
    simpa using f.property.2.1 x 1 1
  let e : End ≃ Z := {
    toFun := fun f => ⟨f.val 1, fun x => by
      rw [← h]
      simpa using f.property.2.1 1 1 x, fun g => by
        simpa using (f.property.2.2 g 1).symm⟩
    invFun := fun z => ⟨fun x => x*z.val, fun x y => add_mul x y _, fun a x b => by
      change a*x*b*z.val = a*(x*z.val)*b
      rw [mul_assoc (a*x), z.property.1 b, ← mul_assoc, mul_assoc a x], fun g x => by
        rw [map_mul,z.property.2]⟩
    left_inv := fun f => Subtype.ext (funext fun x => (h f x).symm)
    right_inv := fun z => Subtype.ext (one_mul z.val)
  }
  exact ⟨e, fun _ => rfl, fun _ _ => rfl, fun f k x => by
    change f.val (k.val x) = x * (k.val 1 * f.val 1)
    rw [h f, h k x, mul_assoc]⟩
