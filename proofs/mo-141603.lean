import OMAStatements.S_mo_141603

theorem OMA.solution : type_of% @OMA.S_mo_141603.main := by
  unfold OMA.S_mo_141603.F
  refine ⟨by fun_prop, by simp, ?_, zero_ne_one⟩
  simpa only [sub_self, mul_one, zero_add] using Complex.sin_two_pi
