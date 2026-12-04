import OMAStatements.S_mo_311826

theorem OMA.solution : type_of% @OMA.S_mo_311826.main := by
  intro G _ _ f h g
  have h1 : f 1 = 0 := by simpa using (show f 1 + f 1 = f 1 from (by simpa using (h 1 1).symm))
  have hp (n : ℕ) : f (g ^ n) = (n:ℤ) * f g := by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, h, ih]; push_cast; ring
  have ho := hp (orderOf g)
  rw [pow_orderOf_eq_one, h1] at ho
  exact (mul_eq_zero.mp ho.symm).resolve_left (by exact_mod_cast (orderOf_pos g).ne')
