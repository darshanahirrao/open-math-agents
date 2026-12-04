import OMAStatements.S_mo_264074

import Mathlib

open Matrix

set_option maxHeartbeats 1500000 in

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264074.main) := by
  classical
  intro claimed
  obtain ⟨c, hc, hall⟩ := claimed 3 3 2 (by decide) (by decide) (by decide)
  let a := min (c/2) (1/2)
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  have hac : a < c := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ha1 : a ≤ 1/2 := min_le_right _ _
  let b := Real.sqrt (1-a^2)
  have circ : b^2 = 1-a^2 := Real.sq_sqrt (by nlinarith)
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![a,0,b; 0,1,0; 0,0,0]
  let V : Matrix (Fin 3) (Fin 3) ℝ := !![a,0,-b; 0,1,0; b,0,a]
  let s (j : Fin 3) : ℝ := if j.val < 2 then 1 else 0
  have ortho : Vᵀ * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [V, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> nlinarith
  have diag : A = 1 * (Matrix.of fun (r : Fin 3) (j : Fin 3) =>
      if r.val = j.val then s j else 0) * Vᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [s,A,V,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three,Matrix.one_apply, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  have ind : LinearIndependent ℝ (fun j : Fin 2 => A.col (Fin.castLE (by decide : 2 ≤ 3) j)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have first := congrFun hg (0 : Fin 3)
    have second := congrFun hg (1 : Fin 3)
    simp [A, Fin.sum_univ_two, Matrix.col] at first second
    fin_cases i
    · exact first.resolve_right ha.ne'
    · exact second
  let cols := Set.range (fun l : Fin 2 => A.col (Fin.castLE (by decide : 2 ≤ 3) l))
  have mem (j : Fin 3) : A.col j ∈ Submodule.span ℝ cols := by
    have m0 : A.col 0 ∈ Submodule.span ℝ cols := Submodule.subset_span ⟨0, rfl⟩
    have m1 : A.col 1 ∈ Submodule.span ℝ cols := Submodule.subset_span ⟨1, rfl⟩
    fin_cases j
    · exact m0
    · exact m1
    · have eq : A.col 2 = (b/a) • A.col 0 := by
        funext i
        fin_cases i <;> simp [A, Matrix.col, ha.ne']
      change A.col 2 ∈ Submodule.span ℝ cols
      rw [eq]
      exact Submodule.smul_mem _ _ m0
  have anti : Antitone s := by
    intro i j hij
    change i.val ≤ j.val at hij
    dsimp only [s]
    split_ifs <;> norm_num <;> omega
  obtain ⟨i, hb⟩ := hall A 1 V s (by simp) ortho anti
    (by intro j; dsimp only [s]; split_ifs <;> norm_num)
    (by intro j; dsimp only [s]; split_ifs <;> norm_num <;> omega) diag ind mem
  have fil : (Finset.univ.filter fun r : Fin 3 => 2-1 ≤ r.val) = {1,2} := by decide
  have support (x : Fin 3 → ℝ) (h : x 0 = 0) : ∀ j : Fin 3, j.val < 2-1 → x j = 0 := by
    intro j hj
    have ze : j = 0 := Fin.ext (by omega)
    simpa only [ze] using h
  let x : Fin 3 → ℝ := ![0,1,0]
  let y : Fin 3 → ℝ := ![0,0,1]
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have e01 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have e02 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  fin_cases i
  · specialize hb x (support x rfl)
    rw [fil] at hb
    change c^2 * (∑ j, (x j)^2) ≤ ∑ r ∈ ({1,2} : Finset (Fin 3)), (∑ j, V (Equiv.swap 0 1 r) j * x j)^2 at hb
    rw [Finset.sum_pair h12, e01, e02] at hb
    norm_num [x,V,Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hb
    nlinarith
  · specialize hb y (support y rfl)
    rw [fil] at hb
    change c^2 * (∑ j, (y j)^2) ≤ ∑ r ∈ ({1,2} : Finset (Fin 3)), (∑ j, V (Equiv.swap 1 1 r) j * y j)^2 at hb
    rw [Finset.sum_pair h12, Equiv.swap_self] at hb
    norm_num [y,V,Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hb
    nlinarith
