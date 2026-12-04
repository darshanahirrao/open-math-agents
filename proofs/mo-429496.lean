import OMAStatements.S_mo_429496

theorem OMA.solution : type_of% @OMA.S_mo_429496.main := by
  intro x
  constructor
  · intro minimum
    have bound := minimum 0
    norm_num at bound
    constructor
    · linarith [neg_le_abs x, neg_le_abs (x-1)]
    · linarith [le_abs_self x, le_abs_self (x-1)]
  · rintro ⟨lo, hi⟩ z
    rw [abs_of_nonneg lo, abs_of_nonpos (sub_nonpos.mpr hi)]
    linarith [le_abs_self z, neg_le_abs (z-1)]
