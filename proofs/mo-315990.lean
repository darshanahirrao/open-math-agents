import OMAStatements.S_mo_315990

theorem OMA.solution : type_of% @OMA.S_mo_315990.main := by
  intro n
  obtain ⟨p,h,prime⟩ := Nat.exists_infinite_primes (n+1)
  exact ⟨p,prime,h⟩
