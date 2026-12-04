import OMAStatements.S_mo_391426

open OMA.S_mo_391426

theorem OMA.solution : type_of% @OMA.S_mo_391426.main := by
  intro n k E
  refine ⟨?_, Finset.card_powersetCard _ _, ?_⟩
  · intro S
    simp only [enumerate, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hs,hk⟩,h1,h2⟩
      exact ⟨hs,hk, Finset.card_image_iff.mp (h1.trans hk.symm),
        Finset.card_image_iff.mp (h2.trans hk.symm)⟩
    · rintro ⟨hs,hk,h1,h2⟩
      exact ⟨⟨hs,hk⟩,(Finset.card_image_iff.mpr h1).trans hk,
        (Finset.card_image_iff.mpr h2).trans hk⟩
  · rw [Finset.card_powersetCard, pow_mul]
    apply (Nat.choose_le_pow _ _).trans
    apply Nat.pow_le_pow_left
    simpa [pow_two] using Finset.card_le_univ E
