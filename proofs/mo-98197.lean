import OMAStatements.S_mo_98197

import Mathlib.Analysis.Matrix.Spectrum

theorem OMA.solution : type_of% @OMA.S_mo_98197.main := by
  intro S hs hd
  have hh : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hs
  let e := hh.eigenvalues
  have he (t : ℝ) : (Matrix.scalar (Fin 3) t - S).det =
      (t-e 0)*(t-e 1)*(t-e 2) := by
    rw [← Matrix.eval_charpoly, hh.charpoly_eq, Fin.prod_univ_three]
    simp [e]
  have hplus := he 1
  have hminus := he (-1)
  norm_num [Matrix.det_fin_three, Matrix.scalar_apply, Matrix.diagonal_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.neg_apply, hs.apply 0 1, hs.apply 0 2, hs.apply 1 2] at hplus hminus
  simp only [show (1 : Fin 3) ≠ 2 from by decide, show (2 : Fin 3) ≠ 1 from by decide,
    show (2 : Fin 3) ≠ 0 from by decide, show (0 : Fin 3) ≠ 2 from by decide, if_false] at hplus hminus
  have hpair : S 0 0*S 1 1 - (S 0 1)^2 + S 2 2*S 1 1 - (S 1 2)^2 +
      S 0 0*S 2 2 - (S 0 2)^2 = e 0*e 1 + e 0*e 2 + e 1*e 2 := by
    linear_combination (hplus - hminus)/2
  have htrace : S 0 0 + S 1 1 + S 2 2 = e 0 + e 1 + e 2 := by
    simpa [Matrix.trace, Fin.sum_univ_three, e] using hh.trace_eq_sum_eigenvalues
  have hz : e 0 * e 1 * e 2 = 0 := by
    simpa [hd, e, Fin.prod_univ_three] using hh.det_eq_prod_eigenvalues.symm
  unfold OMA.S_mo_98197.q0
  rw [hpair, htrace]
  rcases mul_eq_zero.mp hz with hz | h2
  · rcases mul_eq_zero.mp hz with h0 | h1
    · rw [h0]; nlinarith [sq_nonneg (e 1 - e 2)]
    · rw [h1]; nlinarith [sq_nonneg (e 0 - e 2)]
  · rw [h2]; nlinarith [sq_nonneg (e 0 - e 1)]
