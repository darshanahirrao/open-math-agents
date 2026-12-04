import OMAStatements.S_mo_146434

theorem OMA.solution : type_of% @OMA.S_mo_146434.main := by
  intro x y hx hy
  apply (Real.sqrt_le_iff).2
  exact ⟨by positivity, by nlinarith [sq_nonneg (x-y)]⟩
