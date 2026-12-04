import OMAStatements.S_mo_358276

import Mathlib

open OMA.S_mo_358276

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358276.main) := by
  intro all
  have eq : uncutInterior 1 1 = openCube 1 1 := by
    apply Set.Subset.antisymm (fun _ h => h.1)
    intro x hx
    refine ⟨hx, ?_⟩
    intro p hb _ hspan
    have singleton : Set.range p = {p 0} := by
      ext y
      constructor
      · rintro ⟨i,rfl⟩
        rw [Subsingleton.elim i 0]
        rfl
      · rintro rfl
        exact ⟨0,rfl⟩
    rw [singleton, AffineSubspace.mem_affineSpan_singleton] at hspan
    obtain ⟨v, hv, i, h0 | h1⟩ := hb 0
    · have hin := hx i (Set.mem_univ i)
      change 0 < x i ∧ x i < (1 : ℕ) at hin
      rw [hspan, (hv i).2, h0] at hin
      norm_num at hin
    · have hin := hx i (Set.mem_univ i)
      change 0 < x i ∧ x i < (1 : ℕ) at hin
      rw [hspan, (hv i).2, h1] at hin
      norm_num at hin
  have hc : Convex ℝ (openCube 1 1) := convex_pi fun _ _ => convex_Ioo _ _
  haveI : PreconnectedSpace (openCube 1 1) := isPreconnected_iff_preconnectedSpace.mp hc.isPreconnected
  haveI : Nonempty (openCube 1 1) := ⟨⟨fun _ => 1/2, by intro i hi; constructor <;> norm_num⟩⟩
  have ones : regionCount 1 1 = 1 := by
    unfold regionCount
    rw [eq]
    exact Nat.card_unique
  have bad := all 1 1 (by decide) (by decide)
  rw [ones] at bad
  norm_num at bad
