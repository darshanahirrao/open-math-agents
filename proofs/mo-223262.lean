import OMAStatements.S_mo_223262

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_223262.main) := by
  intro h
  letI : TopologicalSpace Bool := ⊤
  haveI : IndiscreteTopology Bool := ⟨rfl⟩
  have prod : TopologicalSpace.SeparableSpace (ℝ → Bool) :=
    ⟨⟨{fun _ => false}, Set.countable_singleton _, dense_indiscrete (Set.singleton_nonempty _)⟩⟩
  exact (not_countable (α := ℝ)) ((h ℝ Bool inferInstance ⟨false, true, by decide⟩).mp prod)
