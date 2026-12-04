import OMAStatements.S_mo_153154

theorem OMA.solution : type_of% @OMA.S_mo_153154.main := by
  intro n C hn hC h
  apply (mul_le_mul_iff_of_pos_right (pow_pos hn 3)).mp
  calc n*n^3 = 4*(n^2/2)^2 := by ring
       _ ≤ 4*(C*Real.sqrt (n^3))^2 := by gcongr <;> positivity
       _ = (4*C^2)*n^3 := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
