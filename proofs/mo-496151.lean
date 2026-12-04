import OMAStatements.S_mo_496151

theorem OMA.solution : type_of% @OMA.S_mo_496151.main := by
  intro α f h
  obtain ⟨x, hx⟩ := h {a | a ∉ f a}
  have contra : x ∈ f x ↔ x ∉ f x := congrArg (fun s : Set α => x ∈ s) hx |> Iff.of_eq
  tauto
