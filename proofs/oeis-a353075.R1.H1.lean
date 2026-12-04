import OMAReductions.R_oeis_a353075_R1
import Mathlib.Tactic.NormNum.Prime

namespace ProductPermutation
open OMA.S_oeis_a353075

private def value (i : ℕ) : ℕ := [
  1, 2, 3, 7, 5, 37, 14, 541, 8101, 223, 23, 73, 13, 1009,
  11, 12097, 46, 22, 4, 6, 8, 10, 12, 16, 18, 15, 9, 21,
  24, 26, 20, 28, 30, 32, 34, 25, 859, 35, 17, 613, 69, 42841,
  39, 1713601, 19, 92, 27, 2549, 38, 43, 33, 1429, 115, 44, 42, 36,
  40, 48, 50, 52, 54, 45, 51, 57, 60, 49, 65, 55, 63, 138,
  66, 56, 58, 62, 64, 68, 70, 72, 74, 41, 3067, 131, 404713, 75,
  107, 77, 8269, 80, 59, 88, 161, 47, 7681, 78, 606721, 29, 76, 2251].getD i 0

private def history : ℕ → List ℕ
  | 0 => [2,1]
  | i+1 => value (i+2) :: history i

private def target (l : List ℕ) : ℕ :=
  l.getD 0 0 * l.getD 1 0 + Int.natAbs ((l.getD 0 0 : ℤ) - l.getD 1 0)

private def Eligible (l : List ℕ) (k : ℕ) := 0 < k ∧ k ∉ l ∧ 1 < Nat.gcd k (target l)
private instance (l k) : Decidable (Eligible l k) := by unfold Eligible; infer_instance

private def primeValues : List ℕ := [3, 7, 37, 541, 613, 859, 1009, 1429, 2251, 2549, 3067, 7681, 8101, 8269, 12097, 42841, 404713, 606721, 1713601]

set_option maxRecDepth 6000 in
private theorem prime_of_mem (q : ℕ) (h : q ∈ primeValues) : q.Prime := by
  simp only [primeValues, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

-- When the target itself is prime, every smaller positive number is coprime to it.
set_option maxRecDepth 8000 in
private theorem certificates : ∀ t : Fin 96, let v := value (t.val+2); let l := history t.val
    Eligible l v ∧ ((target l = v ∧ v ∈ primeValues) ∨ (v ≤ 224 ∧ ∀ k : Fin (min v 224), ¬ Eligible l k.val)) := by
  decide +kernel

private theorem nextAt (i : ℕ) (hi : i < 96) : next (history i) = value (i+2) := by
  obtain ⟨good, alternatives⟩ := certificates ⟨i,hi⟩
  change sInf {k | Eligible (history i) k} = _
  apply le_antisymm (Nat.sInf_le good)
  by_contra! smaller
  let k := sInf {j | Eligible (history i) j}
  have valid : Eligible (history i) k := Nat.sInf_mem (s := {j : ℕ | Eligible (history i) j}) ⟨_,good⟩
  rcases alternatives with ⟨key, member⟩ | ⟨bound, test⟩
  · have coprime : (value (i+2)).Coprime k := (prime_of_mem _ member).coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt valid.1 smaller)
    have one : Nat.gcd k (target (history i)) = 1 := by rw [key]; exact coprime.symm
    have gt := valid.2.2
    omega
  · exact test ⟨k,lt_min smaller (lt_of_lt_of_le smaller bound)⟩ valid

private theorem agree (i : ℕ) (hi : i ≤ 96) : terms i = history i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [terms, history, ih (by omega), nextAt i (by omega)]

private def position (m : ℕ) : ℕ := [0, 1, 2, 3, 19, 5, 20, 4, 21, 27, 22, 15, 23, 13, 7, 26, 24, 39, 25, 45, 31, 28, 18, 11, 29, 36, 30, 47, 32, 96, 33].getD m 0

set_option maxRecDepth 8000 in
theorem covers : OMA.R_oeis_a353075_R1.H1 := by
  have index : ∀ m : Fin 31, 0 < m.val → 0 < position m.val ∧ position m.val ≤ 96 ∧
      (history (position m.val)).reverse.getD (position m.val-1) 0 = m.val := by decide +kernel
  intro m lower upper
  obtain ⟨pos,limit,eqn⟩ := index ⟨m,by omega⟩ lower
  change 0 < position m at pos
  change position m ≤ 96 at limit
  exact ⟨position m,pos,by rw [a,if_neg pos.ne',agree (position m) limit]; exact eqn⟩

end ProductPermutation

theorem OMA.solution : OMA.R_oeis_a353075_R1.H1 := ProductPermutation.covers
