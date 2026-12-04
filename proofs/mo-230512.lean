import OMAStatements.S_mo_230512

theorem OMA.solution : type_of% @OMA.S_mo_230512.main := by
  intro R _ N U h commute
  exact commute 1 N le_rfl le_rfl (by omega)
