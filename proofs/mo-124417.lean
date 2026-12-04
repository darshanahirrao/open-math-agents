import OMAStatements.S_mo_124417

theorem OMA.solution : type_of% @OMA.S_mo_124417.main := by
  refine ⟨(Int.castAddHom ℚ).range, ⟨1, by simp⟩, ?_⟩
  rintro ⟨z, hz⟩
  change (z : ℚ) = 1/2 at hz
  have odd : z * 2 = 1 := by
    exact_mod_cast (eq_div_iff (by norm_num : (2 : ℚ) ≠ 0)).mp hz
  omega
