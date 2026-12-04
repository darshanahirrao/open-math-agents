import OMAStatements.S_mo_183138

theorem OMA.solution : type_of% @OMA.S_mo_183138.main := by
  intro s hs hp hm n
  apply (le_div_iff₀ (by positivity)).2
  calc
    s n * ((n:ℝ)+1) = ∑ _i ∈ Finset.range (n+1), s n := by simp; ring
    _ ≤ ∑ i ∈ Finset.range (n+1), s i := Finset.sum_le_sum fun i hi => hm (by simpa using Finset.mem_range.mp hi)
    _ ≤ ∑' i, s i := hs.sum_le_tsum _ (fun i _ => hp i)
