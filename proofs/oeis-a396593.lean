import OMAStatements.S_oeis_a396593

open OMA.S_oeis_a396593

theorem OMA.solution : type_of% @OMA.S_oeis_a396593.main := by
  intro first
  constructor
  · intro k hk
    have h := first (k + 1) (by omega)
    change (diff k 0 - diff k 1) + (diff k 1 - diff k 0) = 1 at h
    rw [first k hk] at h
    by_cases hz : diff k 1 = 0
    · exact Or.inl hz
    right
    omega
  · intro k n h₀ h₁
    rw [diff]
    rcases h₀ with zero | two <;> rcases h₁ with zero' | two' <;> omega
