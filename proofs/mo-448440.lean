import OMAStatements.S_mo_448440

open OMA.S_mo_448440

theorem OMA.solution : type_of% @OMA.S_mo_448440.main := by
  intro G _ _ hbd H hH r hr
  have step : IsProperRetract H (⊤ : Subgroup G) :=
    ⟨hH, r.comp (⊤ : Subgroup G).subtype, fun x => hr x⟩
  have ext (k : ℕ) (hk : k ∈ retractChainLengths H) : k+1 ∈ retractChainLengths (⊤ : Subgroup G) := by
    obtain ⟨hk,L,start,hL⟩ := hk
    refine ⟨by omega,fun i => Nat.casesOn i ⊤ L,rfl,?_⟩
    intro i hi
    cases i with
    | zero => change IsProperRetract (L 0) (⊤ : Subgroup G); rw [start]; exact step
    | succ j => exact hL j (by omega)
  have h1 : 1 ∈ retractChainLengths H := ⟨by decide,fun _ => H,rfl,fun i hi => by omega⟩
  have finite : (retractChainLengths H).Finite := by
    obtain ⟨B,hB⟩ := hbd
    apply (Set.finite_Iic B).subset
    intro j hj
    have h := hB (ext j hj)
    exact Nat.le_trans (Nat.le_succ j) h
  have hmax := Set.Nonempty.csSup_mem (s := retractChainLengths H) ⟨1,h1⟩ finite
  exact le_csSup hbd (ext _ hmax)
