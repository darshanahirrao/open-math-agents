import OMAReductions.R_oeis_a357595_R1

namespace FactorPermutation
open OMA.S_oeis_a357595

private def elements : Array ℕ := #[
  1, 4, 2, 10, 6, 22, 7, 8, 12, 3, 26, 74, 14, 9,
  46, 122, 15, 16, 17, 18, 19, 5, 21, 11, 20, 24, 25, 13,
  82, 27, 30, 183, 35, 28, 31, 32, 34, 142, 33, 36, 38, 158,
  40, 166, 39, 42, 44, 49, 194, 45, 50, 202, 48, 303, 51, 52,
  54, 37, 55, 56, 29, 57, 63, 58, 60, 65, 262, 47, 23, 62,
  64, 66, 68, 69, 77, 70, 72, 298, 76, 75, 80, 84, 78, 91,
  85, 86, 43, 88, 90, 358, 92, 61, 81, 87, 362, 914, 94, 382,
  93, 96, 98, 398, 95, 99, 105, 100, 102, 110, 104, 71, 543, 106,
  108, 117, 111, 112, 114, 119, 79, 116, 59, 115, 120, 123, 130, 125,
  502, 136, 118, 133, 526, 73, 41, 124, 126, 129, 53, 128, 132, 542,
  121, 131, 135, 134, 138, 566, 89, 140, 141, 144, 146, 143, 145, 148,
  150, 155, 622, 152, 154, 626, 147, 156, 153, 160, 159, 162, 164, 662,
  83, 161, 993, 97, 538, 165, 113, 168, 170, 694, 109, 171, 169, 172,
  174, 175, 718, 177, 176, 180, 178, 734, 182, 746, 67]

private def listed := elements.toList
private def value (i : ℕ) := elements[i]?.getD 0
private def history (i : ℕ) := listed.take i

private theorem extend (i : ℕ) (hi : i < 193) : history (i+1) = history i ++ [value i] := by
  have bound : i < listed.length := hi
  have key : listed.getD i 0 = value i := by simp [listed, value, List.getD_eq_getElem?_getD]
  rw [history, history, List.take_succ_eq_append_getElem bound, List.getElem_eq_getD 0, key]

private def Eligible (l : List ℕ) (k : ℕ) := 0 < k ∧ k ∉ l ∧
  k ≠ l.length + l.getLastD 0 ∧ 1 < Nat.gcd k (l.length + l.getLastD 0)

private instance (l k) : Decidable (Eligible l k) := by unfold Eligible; infer_instance

private def firstIndex (v : ℕ) := (#[193, 0, 2, 9, 1, 21, 4, 6, 7, 13, 3, 23, 8, 27, 12, 16, 17, 18, 19, 20, 24, 22, 5, 68, 25, 26, 10, 29, 33, 60, 30, 34, 35, 38, 36, 32, 39, 57, 40, 44, 42, 132, 45, 86, 46, 49, 14, 67, 52, 47, 50, 54, 55, 136, 56, 58, 59, 61, 63, 120, 64, 91, 69, 62, 70, 65, 71, 192, 72, 73, 75, 109, 76, 131, 11, 79, 78, 74, 82, 118, 80, 92, 28, 168, 81, 84, 85, 93, 87, 146, 88, 83, 90, 98, 96, 102, 99, 171, 100, 103, 105, 193, 106, 193, 108, 104, 111, 193, 112, 178, 107, 114, 115, 174, 116, 121, 119, 113, 128, 117, 122, 140, 15, 123, 133, 125, 134, 193, 137, 135, 124, 141, 138, 129, 143, 142, 127, 193, 144, 193, 147, 148, 37, 151, 149, 152, 150, 160, 153, 193, 154, 193, 157, 162, 158, 155, 161, 193, 41, 164, 163, 169, 165, 193, 166, 173, 43, 193, 175, 180, 176, 179, 181, 193, 182, 183, 186, 185, 188, 193, 187, 193, 190, 31, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 48, 193, 193, 193, 193, 193, 193, 193, 51, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 66, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 77, 193, 193, 193, 193, 53, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 89, 193, 193, 193, 94, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 97, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 101, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 126, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 130, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 172, 193, 193, 193, 139, 110, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 145, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 156, 193, 193, 193, 159, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 167, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 177, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 184, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 189, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 191, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 95, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 193, 170] : Array ℕ)[v]?.getD 193

private theorem has_value (t k : ℕ) (lo : k < t) (hi : t ≤ 193) : value k ∈ history t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [extend t (by omega), List.mem_append]
    by_cases h : k=t
    · exact Or.inr (by simp [h])
    · exact Or.inl (ih (by omega) (by omega))

private def Miss (i j : ℕ) :=
  let d := i + value (i-1)
  Nat.gcd j d ≤ 1 ∨ j = 0 ∨ j = d ∨ (firstIndex j < i ∧ value (firstIndex j) = j)
private instance (i j) : Decidable (Miss i j) := by unfold Miss; infer_instance

private theorem trigger (i : ℕ) (hi : i+1 ≤ 193) :
    (history (i+1)).length + (history (i+1)).getLastD 0 = i+1+value i := by
  have len : (history (i+1)).length = i+1 := by
    change (listed.take (i+1)).length = i+1
    rw [List.length_take, Nat.min_eq_left (show i+1 ≤ listed.length from hi)]
  rw [len, extend i (by omega), List.getLastD_concat]

private def row (i : ℕ) : Bool :=
  decide (Eligible (history i) (value i)) && (List.range (value i)).all (fun j => decide (Miss i j))

set_option maxRecDepth 8000 in
private theorem table : (List.range 193).all (fun i => i == 0 || row i) = true := by
  decide +kernel

private theorem certificates (t : Fin 193) (pos : 0 < t.val) :
    Eligible (history t.val) (value t.val) ∧ ∀ j : Fin (value t.val), Miss t.val j.val := by
  have outcome := List.all_eq_true.mp table t.val (List.mem_range.mpr t.isLt)
  have done : row t.val = true := by simpa [Nat.ne_of_gt pos] using outcome
  rw [row, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at done
  exact ⟨done.1, fun j => of_decide_eq_true (done.2 j.val (List.mem_range.mpr j.isLt))⟩

set_option maxRecDepth 7000 in
private theorem nextAt (i : ℕ) (hi : i < 193) : next (history i) = value i := by
  cases i with
  | zero => rfl
  | succ i =>
    have ne : history (i+1) ≠ [] := by rw [extend i (by omega)]; simp
    rw [next, if_neg ne]
    obtain ⟨good, minimal⟩ := certificates ⟨i+1,hi⟩ (Nat.succ_pos i)
    change sInf {j | Eligible (history (i+1)) j} = _
    apply le_antisymm (Nat.sInf_le good)
    by_contra! smaller
    let j := sInf {k : ℕ | Eligible (history (i+1)) k}
    have yes : Eligible (history (i+1)) j := Nat.sInf_mem (s := {k : ℕ | Eligible (history (i+1)) k}) ⟨_,good⟩
    obtain ⟨positive,unused,ne,gt⟩ := yes
    rw [trigger i (by omega)] at ne gt
    have reject := minimal ⟨j,smaller⟩
    change Nat.gcd j (i+1+value i) ≤ 1 ∨ j = 0 ∨ j = i+1+value i ∨ (firstIndex j < i+1 ∧ value (firstIndex j) = j) at reject
    rcases reject with h | h | h | h
    · exact Nat.not_le_of_gt gt h
    · exact positive.ne' h
    · exact ne h
    · apply unused
      rw [← h.2]
      exact has_value _ _ h.1 (by omega)

private theorem agree (i : ℕ) (hi : i ≤ 193) : pre i = history i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pre, extend i (by omega), ih (by omega), nextAt i (by omega)]

private def position (m : ℕ) : ℕ := [0, 0, 2, 9, 1, 21, 4, 6, 7, 13, 3, 23, 8, 27, 12, 16, 17, 18, 19, 20, 24, 22, 5, 68, 25, 26, 10, 29, 33, 60, 30, 34, 35, 38, 36, 32, 39, 57, 40, 44, 42, 132, 45, 86, 46, 49, 14, 67, 52, 47, 50, 54, 55, 136, 56, 58, 59, 61, 63, 120, 64, 91, 69, 62, 70, 65, 71, 192, 72, 73, 75, 109, 76, 131, 11, 79, 78, 74, 82, 118, 80, 92, 28, 168, 81, 84, 85, 93, 87, 146, 88, 83, 90, 98, 96, 102, 99, 171, 100, 103, 105].getD m 0

theorem covers : OMA.R_oeis_a357595_R1.H1 := by
  have index : ∀ m : Fin 101, 0 < m.val → position m.val < 193 ∧ value (position m.val) = m.val := by decide +kernel
  intro m lower upper
  obtain ⟨limit,eqn⟩ := index ⟨m,by omega⟩ lower
  change position m < 193 at limit
  exact ⟨position m, by rw [a, agree (position m) limit.le, nextAt (position m) limit, eqn]⟩

end FactorPermutation

theorem OMA.solution : OMA.R_oeis_a357595_R1.H1 := FactorPermutation.covers
