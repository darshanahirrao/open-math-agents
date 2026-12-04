import OMAStatements.S_mo_235103

theorem OMA.solution : type_of% @OMA.S_mo_235103.main := by
  intro f a b hab continuous start
  constructor
  · intro nonzero t ht
    by_contra! neg
    obtain ⟨u,hu,zero⟩ := intermediate_value_Icc' ht.1 (continuous.mono (Set.Icc_subset_Icc le_rfl ht.2)) (show 0 ∈ Set.Icc (f t) (f a) from ⟨neg,start.le⟩)
    exact nonzero u ⟨hu.1,hu.2.trans ht.2⟩ zero
  · exact fun positive t ht => (positive t ht).ne'
