import OMAReductions.R_oeis_a000079_R1_H2_R1

open OMA.S_oeis_a000079

namespace UniformHailstoneDescent

-- The pair (a,b) represents the value a*t+b for every natural quotient t.
private def cert (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (a ≤ 8192 ∧ b < r)
  | f+1, a, b =>
    if a ≤ 8192 ∧ b < r then true
    else if a % 2 = 0 then
      if b % 2 = 0 then cert r f (a/2) (b/2)
      else cert r f (3*a) (3*b+1)
    else false

private theorem sound (r t : ℕ) (fuel : ℕ) :
    ∀ a b, cert r fuel a b = true → ∃ k, hailstoneStep^[k] (a*t+b) < 8192*t+r := by
  have finish (a b : ℕ) (h : a ≤ 8192 ∧ b < r) :
      ∃ k, hailstoneStep^[k] (a*t+b) < 8192*t+r :=
    ⟨0,Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ h.1) h.2⟩
  induction fuel with
  | zero =>
    intro a b h
    exact finish a b (of_decide_eq_true h)
  | succ f ih =>
    intro a b h
    by_cases done : a ≤ 8192 ∧ b < r
    · exact finish a b done
    by_cases ha : a % 2 = 0
    · have aeq : a = 2*(a/2) := by omega
      have mulEq : a*t = 2*((a/2)*t) := by conv_lhs => rw [aeq, Nat.mul_assoc]
      have advance (v : ℕ) (e : hailstoneStep (a*t+b) = v)
          (rest : ∃ k, hailstoneStep^[k] v < 8192*t+r) :
          ∃ k, hailstoneStep^[k] (a*t+b) < 8192*t+r := by
        obtain ⟨k,hk⟩ := rest
        exact ⟨k+1,by rwa [Function.iterate_succ_apply,e]⟩
      by_cases hb : b % 2 = 0
      · apply advance ((a/2)*t+b/2) _ (ih _ _ (by simpa [cert, done, ha, hb] using h))
        unfold hailstoneStep
        rw [if_pos (by omega)]
        omega
      · apply advance (3*a*t+(3*b+1)) _ (ih _ _ (by simpa [cert, done, ha, hb] using h))
        unfold hailstoneStep
        rw [if_neg (by omega)]
        ring
    · simp [cert,done,ha] at h

private def residues : List ℕ := [231, 423, 583, 615, 679, 935, 999, 1191, 1447, 1607, 1703, 2023, 2471, 2631, 2663, 3047, 3143, 3495, 3559, 3655, 3687, 3911, 4071, 4199, 4327, 4455, 4519, 4679, 4711, 5031, 5095, 5191, 5543, 5607, 5703, 5799, 5959, 6119, 6215, 6375, 6567, 6631, 6727, 6983, 7079, 7143, 7239, 7399, 7495, 7591, 7655, 7751, 7847, 7911, 8007, 8103, 8167]

private theorem checked : residues.all (fun r => cert r 21 8192 r) = true := by
  decide +kernel

end UniformHailstoneDescent

theorem OMA.solution : OMA.R_oeis_a000079_R1_H2_R1.H1 := by
  intro n _ _ h
  have hr : n % 8192 ∈ UniformHailstoneDescent.residues := h
  have ok := List.all_eq_true.mp UniformHailstoneDescent.checked (n % 8192) hr
  have ans := UniformHailstoneDescent.sound (n % 8192) (n/8192) 21 8192 (n % 8192) ok
  rwa [Nat.div_add_mod n 8192] at ans
