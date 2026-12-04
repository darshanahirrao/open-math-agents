import OMAStatements.S_mo_440511

theorem OMA.solution : type_of% @OMA.S_mo_440511.main := by
  intro K f
  rw [lipschitzWith_iff_dist_le_mul]
  simp only [Real.dist_eq]
  constructor
  · intro h x d
    simpa using h (x+d) x
  · intro h x y
    simpa using h y (x-y)
