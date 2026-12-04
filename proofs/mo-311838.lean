import OMAStatements.S_mo_311838

open Polynomial Matrix

theorem OMA.solution : type_of% @OMA.S_mo_311838.main := by
  intro k _
  have poly (a b : k) : Matrix.charpoly !![0,a;b,0] = X^2 - C (a*b) := by
    simp [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, sub_eq_add_neg]
  constructor
  · rintro ⟨a,b,_,_,good⟩ two
    rw [poly, separable_def] at good
    have dc : derivative ((X : k[X])^2-C (a*b)) = 0 := by simp [derivative_pow, two]
    rw [dc, isCoprime_zero_right] at good
    have zero := natDegree_eq_zero_of_isUnit good
    rw [← poly, Matrix.charpoly_natDegree_eq_dim] at zero
    simp at zero
  · intro two
    refine ⟨1,1,one_ne_zero,one_ne_zero,?_⟩
    rw [poly, one_mul]
    exact separable_X_pow_sub_C 1 (by simpa using two) one_ne_zero
