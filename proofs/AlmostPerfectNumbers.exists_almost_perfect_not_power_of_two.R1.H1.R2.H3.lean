import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2

open scoped ArithmeticFunction.sigma
open Finset

theorem OMA.solution : OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2.H3 := by
  rintro a _ ha hodd hm he s rfl
  have hs : 1 < s := by by_contra! h; interval_cases s <;> norm_num at hm
  have hs2 : s < s^2 := by nlinarith
  have inc : ({1,s,s^2} : Finset ℕ) ⊆ (s^2).divisors := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    have hn : s ≠ 0 := by omega
    rcases hi with hi | hi | hi <;> rw [hi] <;> simp [Nat.mem_divisors, pow_two, hn]
  have bound := Finset.sum_le_sum_of_subset (f := id) inc
  have h1s : (1:ℕ) ≠ s := by omega
  have h1ss : (1:ℕ) ≠ s^2 := by omega
  simp [h1s, h1ss, hs2.ne, ← ArithmeticFunction.sigma_one_apply] at bound
  have pos : 0 < 2^(a+1) := by positivity
  have q : 2^(a+1)-1+1 = 2^a*2 := by rw [← pow_succ]; omega
  have le : 2^(a+1) ≤ s := by
    by_contra! h
    have b := Nat.mul_le_mul_left (2^(a+1)-1) bound
    have c := Nat.mul_le_mul_right (s+1) (show s ≤ 2^(a+1)-1 from by omega)
    have e := congrArg (fun z : ℕ => z*s^2) q
    nlinarith
  have hn : 2^(a+1) ≠ s := by
    intro eq
    obtain ⟨k,hk⟩ := hodd
    rw [← eq, pow_two, pow_succ 2 a] at hk
    ring_nf at hk
    omega
  exact lt_of_le_of_ne le hn
