import OMAStatements.S_mo_260813

-- The two residues must each be at most 4. Check the 1212 nonzero residue classes.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260813.main) := by
  rintro ⟨m, lo, hi, h₁, h₂⟩
  have box : ∀ k : Fin 1213, 1 ≤ k.val →
      ¬ (245 * (245 * k.val % 1213) ≤ 1213 ∧ 245 * (1188 * k.val % 1213) ≤ 1213) := by
    decide +kernel
  exact box ⟨m, hi⟩ lo ⟨h₁, h₂⟩
