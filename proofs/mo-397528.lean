import OMAStatements.S_mo_397528

import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397528.main := by
  classical
  intro g
  have tail (S : AddSubmonoid ℕ) (hg : ((S : Set ℕ)ᶜ).encard = g)
      (x : ℕ) (hx : 2*g < x) : x ∈ S := by
    by_contra gap
    let f (i : Fin (g+1)) : ℕ := if (i : ℕ) ∈ S then x-i else i
    have maps : Set.MapsTo f Set.univ (S : Set ℕ)ᶜ := by
      intro i _
      change f i ∉ S
      by_cases hi : (i : ℕ) ∈ S
      · simp only [f, if_pos hi]
        intro hc
        have both := S.add_mem hi hc
        have eq : (i : ℕ) + (x - i) = x := by have := i.isLt; omega
        exact gap (eq ▸ both)
      · simpa only [f, if_neg hi] using hi
    have inj : Function.Injective f := by
      intro i j h
      have hi := i.isLt
      have hj := j.isLt
      apply Fin.ext
      dsimp only [f] at h
      split_ifs at h <;> omega
    have b := Set.encard_le_encard_of_injOn maps inj.injOn
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, hg] at b
    exact_mod_cast (Nat.not_succ_le_self g) (by exact_mod_cast b)
  let code (S : {S : AddSubmonoid ℕ | ((S : Set ℕ)ᶜ).encard = g}) : Set (Fin (2*g+1)) :=
    {i | (i : ℕ) ∈ S.val}
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective code
  intro S T h
  apply Subtype.ext
  ext x
  by_cases hx : x < 2*g+1
  · exact Set.ext_iff.mp h ⟨x, hx⟩
  · exact iff_of_true (tail S.val S.property x (by omega)) (tail T.val T.property x (by omega))
