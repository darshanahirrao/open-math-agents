import OMAStatements.S_mo_87914

theorem OMA.solution : type_of% @OMA.S_mo_87914.main := by
  rintro _ g h rfl
  have e : g^2 + h^2 - g^2 = h^2 := by ring
  rw [e, Real.sqrt_sq_eq_abs]
  exact ⟨by positivity, by nlinarith [sq_nonneg h], (le_total 0 h).elim (fun hp => Or.inl (abs_of_nonneg hp).symm) (fun hn => Or.inr (by rw [abs_of_nonpos hn, neg_neg]))⟩
