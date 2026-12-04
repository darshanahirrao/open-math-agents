import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2

open scoped ArithmeticFunction.sigma
open Finset

theorem OMA.solution : OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2.H1 := by
  intro a m ha _ hm he hthree
  obtain ⟨d, rfl⟩ := hthree
  have hd : 0 < d := by omega
  have hi : ({d,3*d} : Finset ℕ) ⊆ (3*d).divisors := by
    intro i h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl <;> simp [Nat.mem_divisors, hd.ne']
  have bound := Finset.sum_le_sum_of_subset (f := id) hi
  have hdif : d ≠ 3*d := by omega
  simp [hdif, ← ArithmeticFunction.sigma_one_apply] at bound
  have four : 4 ≤ 2^(a+1) := by
    calc
      4 = 2^2 := by norm_num
      _ ≤ 2^(a+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have q : 2^(a+1) - 1 + 1 = 2^a * 2 := by rw [← pow_succ]; omega
  nlinarith [Nat.mul_le_mul (show 3 ≤ 2^(a+1)-1 from by omega) (show d + 3*d ≤ σ 1 (3*d) from bound),
    Nat.mul_le_mul_left (2^(a+1)-1) (show d+3*d ≤ σ 1 (3*d) from bound),
    Nat.mul_le_mul_right d (show 3 ≤ 2^(a+1)-1 from by omega),
    congrArg (fun z : ℕ => z * (3*d)) q]
