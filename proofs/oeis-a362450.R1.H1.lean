import OMAReductions.R_oeis_a362450_R1

open OMA.S_oeis_a362450

theorem OMA.solution : OMA.R_oeis_a362450_R1.H1 := by
  intro n hn
  exact (by decide +kernel : ∀ i : Fin 9, T i.val 0 ≤ 1) ⟨n,by omega⟩
