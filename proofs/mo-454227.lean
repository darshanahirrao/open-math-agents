import OMAStatements.S_mo_454227

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_454227.main) := by
  intro hall
  obtain ⟨nodes, weights, hm⟩ := hall 3 (by decide)
  let x := nodes 0
  let y := nodes 1
  let a := weights 0
  let b := weights 1
  have h0 : a+b = 2 := by simpa [a,b,Fin.sum_univ_two] using hm 0 (by decide)
  have h1 : a*x+b*y = 0 := by simpa [a,b,x,y,Fin.sum_univ_two] using hm 1 (by decide)
  have h2 : a*x^2+b*y^2 = 2/3 := by
    have h := hm 2 (by decide)
    norm_num [Fin.sum_univ_two] at h
    change (∑ i : Fin 2, weights i * nodes i ^ 2) = 2/3 at h
    simpa only [Fin.sum_univ_two, a, b, x, y] using h
  have h3 : a*x^3+b*y^3 = 0 := by simpa [a,b,x,y,Fin.sum_univ_two, show ¬Even 3 from by decide] using hm 3 (by decide)
  have prod : (2:ℚ)/3 + 2*x*y = 0 := by
    linear_combination -h2 + (x+y)*h1 - x*y*h0
  have sum : x+y = 0 := by
    linear_combination (3/2 : ℚ) * (h3 - (x+y)*h2 + x*y*h1)
  have ns : ¬ IsSquare (3:ℚ) := by norm_num
  apply ns
  refine ⟨3*x, ?_⟩
  have ey : y = -x := by linarith
  rw [ey] at prod
  nlinarith
