import OMAStatements.S_mo_501482

open OMA.S_mo_501482

private def pad (x : Bool × Bool) := (x, x.1 && x.2)

theorem OMA.solution : type_of% @OMA.S_mo_501482.main := by
  refine ⟨pad, ?_, ?_, ?_, ?_⟩
  · decide
  · refine ⟨rfl, fun x => (x,false), fun x => ((x,false),false), ?_, ?_, ?_⟩
    · unfold GaloisConnection
      decide
    · unfold GaloisConnection
      decide
    · funext x; cases x <;> rfl
  · refine ⟨rfl, fun x => (false,x), fun x => ((false,x),false), ?_, ?_, ?_⟩
    · unfold GaloisConnection
      decide
    · unfold GaloisConnection
      decide
    · funext x; cases x <;> rfl
  · rintro ⟨_, l, r, hl, hr, compat⟩
    let topPair : Bool × Bool := (true,true)
    have hl' : l topPair = topPair := le_antisymm le_top ((hl _ _).mp le_rfl)
    have bound : r topPair ≤ (topPair,false) := (hr _ _).mpr le_rfl
    have eqn : pad (l topPair) = r topPair := congrFun compat topPair
    rw [← eqn, hl'] at bound
    exact (by decide : ¬ pad (true,true) ≤ ((true,true),false)) bound
