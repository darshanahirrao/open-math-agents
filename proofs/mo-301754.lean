import OMAStatements.S_mo_301754

theorem OMA.solution : type_of% @OMA.S_mo_301754.main := by
  intro a g f w ha
  have hpos : 0 < 1+a := by linarith
  by_cases hw : 0 ≤ g+w <;> by_cases hf : 0 ≤ f+g <;>
    simp [max_def, hw, hf, eq_div_iff hpos.ne'] <;>
    constructor <;> intro h <;>
    first | nlinarith | nlinarith [mul_nonneg ha hw] |
      nlinarith [mul_neg_of_neg_of_pos (lt_of_not_ge hw) hpos]
