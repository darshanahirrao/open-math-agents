import OMAStatements.S_mo_369021

namespace LatinFour

-- In GF(4), xor is addition and the cycle 1 → 2 → 3 → 1 multiplies by ω.
private def scale (x : Fin 4) : Fin 4 := ![0, 2, 3, 1] x

private def mix (f : Fin 4 → Fin 4) (x : Fin 3 → Fin 4) (i : Fin 3) : Fin 4 :=
  x 0 ^^^ x 1 ^^^ x 2 ^^^ f (x i)

private theorem coordinates (x : Fin 3 → Fin 4) : x = ![x 0, x 1, x 2] := by
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 4000000 in
theorem construction : OMA.S_mo_369021.IsMOLH 4 3 (fun i x => mix scale x i) := by
  constructor
  · intro c a x
    rw [coordinates x]
    exact (by decide : ∀ c a : Fin 3, ∀ u v w : Fin 4,
      Function.Bijective fun s => mix scale (Function.update ![u,v,w] a s) c) c a _ _ _
  · rw [← Finite.injective_iff_bijective]
    apply Function.LeftInverse.injective (g := mix (scale ∘ scale))
    intro x
    rw [coordinates x]
    funext i
    exact (by decide : ∀ a b c : Fin 4, ∀ i : Fin 3,
      mix (scale ∘ scale) (mix scale ![a,b,c]) i = ![a,b,c] i) _ _ _ i

end LatinFour

theorem OMA.solution : type_of% @OMA.S_mo_369021.main := ⟨_, LatinFour.construction⟩
