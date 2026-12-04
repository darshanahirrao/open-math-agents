import OMAStatements.S_mo_284765

theorem OMA.solution : type_of% @OMA.S_mo_284765.main := by
  intro a b R n ha hb
  calc ‖a^n + b^n‖ ≤ ‖a^n‖ + ‖b^n‖ := norm_add_le _ _
       _ ≤ R^n + R^n := by
         rw [norm_pow, norm_pow]
         exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ha _) (pow_le_pow_left₀ (norm_nonneg _) hb _)
       _ = 2 * R^n := (two_mul _).symm
