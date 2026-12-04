import OMAStatements.S_mo_319154

theorem OMA.solution : type_of% @OMA.S_mo_319154.main := by
  intro C A B hC hA hB
  let e := Real.sqrt (B / (C*A+1))
  have pos : 0 < B/(C*A+1) := by positivity
  have ep : 0 < e := Real.sqrt_pos.2 pos
  have square : e^2 * (C*A+1) = B := (eq_div_iff (by positivity)).mp (Real.sq_sqrt pos.le)
  refine ⟨e, ep, ?_⟩
  calc C*A*e^4 = (e^2*(C*A+1)-e^2)*e^2 := by ring
       _ < B*e^2 := by rw [square]; exact mul_lt_mul_of_pos_right (sub_lt_self _ (by positivity)) (by positivity)
