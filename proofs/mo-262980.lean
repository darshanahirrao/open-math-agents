import OMAStatements.S_mo_262980

theorem OMA.solution : type_of% @OMA.S_mo_262980.main := by
  intro a b
  let f (x : ℝ) : ℝ := if 0 ≤ a*x+b then 1 else 0
  refine ⟨(f 1-f (-1))/2, (f 1+f (-1))/2, ?_⟩
  intro x hx
  change _ = f x
  rcases hx with rfl | rfl <;> ring
