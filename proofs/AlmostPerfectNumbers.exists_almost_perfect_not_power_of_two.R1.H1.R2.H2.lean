import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2

open scoped ArithmeticFunction.sigma
open Finset

theorem OMA.solution : OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2.H2 := by
  intro a m ha ho hm he
  have hn : m ≠ 0 := by omega
  have hprod : Odd ((2^(a+1)-1) * σ 1 m) := by
    apply Nat.odd_iff.mpr
    omega
  have hsum := (Nat.odd_mul.mp hprod).2
  rw [ArithmeticFunction.sigma_one_apply] at hsum
  have hfilter : m.divisors.filter (fun i => Odd i) = m.divisors := by
    apply Finset.filter_true_of_mem
    intro i hi
    obtain ⟨k, hk⟩ := (Nat.mem_divisors.mp hi).1
    rw [hk] at ho
    exact (Nat.odd_mul.mp ho).1
  have hcard := (Finset.odd_sum_iff_odd_card_odd (s := m.divisors) id).mp hsum
  change Odd ((m.divisors.filter (fun i => Odd i)).card) at hcard
  rw [hfilter, Nat.card_divisors hn] at hcard
  have ev (p : ℕ) (hp : p ∈ m.primeFactors) : m.factorization p = 2*(m.factorization p/2) := by
    obtain ⟨k,e⟩ := Finset.dvd_prod_of_mem (fun q => m.factorization q + 1) hp
    rw [e] at hcard
    have h := Nat.odd_iff.mp (Nat.odd_mul.mp hcard).1
    omega
  let s := ∏ p ∈ m.primeFactors, p ^ (m.factorization p/2)
  have sq : m = s^2 := by
    calc
      m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := Nat.prod_primeFactors_pow_factorization hn
      _ = s^2 := by
        rw [show s^2 = ∏ p ∈ m.primeFactors, (p ^ (m.factorization p/2))^2 from (Finset.prod_pow ..).symm]
        apply Finset.prod_congr rfl
        intro p hp
        rw [← pow_mul]
        congr 1
        have := ev p hp
        omega
  have sodd : Odd s := by rw [sq, pow_two] at ho; exact (Nat.odd_mul.mp ho).1
  have hs : 1 < s := by by_contra! h; interval_cases s <;> norm_num at sq <;> omega
  refine ⟨s,sq,sodd,hs,?_⟩
  intro prime
  rw [sq, ArithmeticFunction.sigma_one_apply_prime_pow prime] at he
  norm_num [Finset.sum_range_succ] at he
  have q : 2^(a+1)-1+1 = 2^a*2 := by rw [← pow_succ]; have := Nat.one_le_two_pow (n := a+1); omega
  have mulq := congrArg (fun z : ℕ => z*s^2) q
  have eq : (2^(a+1)-1)*(s+1) + 1 = s^2 := by nlinarith
  have hp : 0 < 2^(a+1) := by positivity
  have fac : (s+1) * (2^(a+1)) = (s+1)*s := by
    have hq : 2^(a+1)-1+1 = 2^(a+1) := by omega
    nlinarith [congrArg (fun z : ℕ => z*(s+1)) hq]
  have se : 2^(a+1) = s := Nat.eq_of_mul_eq_mul_left (by omega : 0 < s+1) fac
  obtain ⟨k,hk⟩ := sodd
  rw [← se, pow_succ 2 a] at hk
  omega
