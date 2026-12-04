import OMAStatements.S_mo_317368

theorem OMA.solution : type_of% @OMA.S_mo_317368.main := by
  intro p _ F a h
  obtain ⟨z,root,near,_⟩ := hensels_lemma h
  exact ⟨z,root,near⟩
