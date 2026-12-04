import OMAStatements.S_mo_285531

theorem OMA.solution : type_of% @OMA.S_mo_285531.main := by
  have second (s : ℝ) : deriv (deriv (fun x : ℝ => s*x^2)) 0 = 2*s := by
    have first : deriv (fun x : ℝ => s*x^2) = fun x => s*(2*x) := by
      funext x
      simpa using ((hasDerivAt_pow 2 x).const_mul s).deriv
    rw [first]
    simpa [mul_comm] using (((hasDerivAt_id (0:ℝ)).const_mul 2).const_mul s).deriv
  dsimp only
  simp_rw [second]
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num
