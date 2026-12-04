import OMAStatements.S_mo_69588

theorem OMA.solution : type_of% @OMA.S_mo_69588.main := by
  intro J x hJ
  constructor
  · intro h
    rcases lt_trichotomy x 0 with hx | hx | hx
    · linarith [mul_nonneg_of_nonpos_of_nonpos hJ (Real.arctan_le_zero.mpr hx.le)]
    · exact hx
    · linarith [mul_nonpos_of_nonpos_of_nonneg hJ (Real.arctan_nonneg.mpr hx.le)]
  · rintro rfl
    simp
