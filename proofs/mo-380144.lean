import OMAStatements.S_mo_380144

theorem OMA.solution : type_of% @OMA.S_mo_380144.main := by
  exact fun _ f => Function.cantor_injective f
