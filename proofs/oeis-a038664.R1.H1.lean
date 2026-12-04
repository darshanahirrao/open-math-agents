import OMAReductions.R_oeis_a038664_R1
import Mathlib.Tactic.NormNum.Prime

-- Left endpoints of consecutive prime pairs, indexed by half their gap.
private def start (n : ℕ) : ℕ := [0, 3, 7, 23, 89, 139, 199, 113, 1831, 523, 887, 1129, 1669, 2477, 2971, 4297, 5591, 1327, 9551, 30593, 19333, 16141, 15683, 81463, 28229, 31907, 19609, 35617, 82073, 44293, 43331, 34061, 89689, 162143, 134513, 173359, 31397, 404597, 212701, 188029, 542603].getD n 0

private def divisor (i j : ℕ) := (([
  [0],
  [0, 2],
  [0, 2, 3, 2],
  [0, 2, 5, 2, 3, 2],
  [0, 2, 7, 2, 3, 2, 5, 2],
  [0, 2, 3, 2, 11, 2, 5, 2, 3, 2],
  [0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2],
  [0, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2],
  [0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2],
  [0, 2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2],
  [0, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2],
  [0, 2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2],
  [0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2],
  [0, 2, 37, 2, 3, 2, 13, 2, 5, 2, 3, 2, 19, 2, 47, 2, 3, 2, 5, 2, 11, 2, 3, 2, 41, 2],
  [0, 2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 19, 2, 3, 2, 29, 2, 7, 2, 3, 2, 41, 2, 5, 2, 3, 2],
  [0, 2, 3, 2, 11, 2, 13, 2, 3, 2, 59, 2, 31, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 29, 2, 3, 2, 5, 2],
  [0, 2, 7, 2, 3, 2, 29, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 71, 2, 31, 2, 3, 2, 5, 2, 41, 2, 3, 2, 7, 2],
  [0, 2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2],
  [0, 2, 41, 2, 3, 2, 19, 2, 11, 2, 3, 2, 73, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 61, 2, 3, 2, 11, 2, 7, 2, 3, 2],
  [0, 2, 5, 2, 3, 2, 37, 2, 71, 2, 3, 2, 5, 2, 127, 2, 3, 2, 7, 2, 11, 2, 3, 2, 17, 2, 67, 2, 3, 2, 113, 2, 5, 2, 3, 2, 109, 2],
  [0, 2, 3, 2, 61, 2, 83, 2, 3, 2, 23, 2, 5, 2, 3, 2, 11, 2, 37, 2, 3, 2, 5, 2, 13, 2, 3, 2, 19, 2, 17, 2, 3, 2, 107, 2, 7, 2, 3, 2],
  [0, 2, 3, 2, 5, 2, 67, 2, 3, 2, 31, 2, 29, 2, 3, 2, 107, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, 103, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2],
  [0, 2, 5, 2, 3, 2, 29, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 41, 2, 3, 2, 113, 2, 23, 2, 3, 2, 19, 2, 5, 2, 3, 2, 11, 2, 79, 2, 3, 2, 5, 2],
  [0, 2, 3, 2, 41, 2, 257, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 227, 2, 3, 2, 13, 2, 11, 2, 3, 2, 149, 2, 5, 2, 3, 2],
  [0, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 31, 2, 61, 2, 3, 2, 47, 2, 13, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 59, 2, 3, 2, 5, 2, 23, 2, 3, 2, 17, 2, 7, 2, 3, 2],
  [0, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 137, 2, 3, 2, 5, 2, 7, 2, 3, 2, 37, 2, 11, 2, 3, 2, 109, 2, 19, 2, 3, 2, 17, 2, 5, 2, 3, 2, 43, 2, 89, 2, 3, 2, 5, 2],
  [0, 2, 3, 2, 11, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 67, 2, 29, 2, 3, 2, 73, 2, 41, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 43, 2, 3, 2, 5, 2, 11, 2, 3, 2],
  [0, 2, 3, 2, 179, 2, 7, 2, 3, 2, 23, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 157, 2, 29, 2, 3, 2, 5, 2, 43, 2, 3, 2, 7, 2, 101, 2, 3, 2, 181, 2, 13, 2, 3, 2, 19, 2, 5, 2, 3, 2, 53, 2],
  [0, 2, 5, 2, 3, 2, 211, 2, 79, 2, 3, 2, 5, 2, 23, 2, 3, 2, 103, 2, 11, 2, 3, 2, 53, 2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2, 47, 2, 157, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 41, 2, 3, 2, 17, 2],
  [0, 2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 73, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 127, 2, 3, 2, 19, 2, 97, 2, 3, 2, 43, 2, 5, 2, 3, 2, 101, 2, 11, 2, 3, 2, 5, 2, 61, 2, 3, 2],
  [0, 2, 17, 2, 3, 2, 7, 2, 19, 2, 3, 2, 89, 2, 5, 2, 3, 2, 67, 2, 7, 2, 3, 2, 5, 2, 191, 2, 3, 2, 131, 2, 103, 2, 3, 2, 17, 2, 31, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 43, 2, 3, 2],
  [0, 2, 23, 2, 3, 2, 11, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 53, 2, 173, 2, 3, 2, 5, 2, 89, 2, 3, 2, 73, 2, 103, 2, 3, 2, 7, 2, 13, 2, 3, 2, 67, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 109, 2, 3, 2, 149, 2],
  [0, 2, 3, 2, 257, 2, 5, 2, 3, 2, 19, 2, 271, 2, 3, 2, 5, 2, 109, 2, 3, 2, 283, 2, 13, 2, 3, 2, 73, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 53, 2, 61, 2, 3, 2, 5, 2, 19, 2, 3, 2, 43, 2, 17, 2, 3, 2, 7, 2, 11, 2, 3, 2],
  [0, 2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 167, 2, 3, 2, 31, 2, 17, 2, 3, 2, 257, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 127, 2, 157, 2, 3, 2, 5, 2, 79, 2, 3, 2, 59, 2, 241, 2, 3, 2, 7, 2, 61, 2, 3, 2, 19, 2, 5, 2, 3, 2],
  [0, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 23, 2, 3, 2, 29, 2, 7, 2, 3, 2, 13, 2, 19, 2, 3, 2, 83, 2, 5, 2, 3, 2, 157, 2, 197, 2, 3, 2, 5, 2, 239, 2, 3, 2, 7, 2, 11, 2, 3, 2, 53, 2, 37, 2, 3, 2, 23, 2, 5, 2, 3, 2, 59, 2],
  [0, 2, 3, 2, 53, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 281, 2, 3, 2, 13, 2, 7, 2, 3, 2, 83, 2, 41, 2, 3, 2, 11, 2, 5, 2, 3, 2, 317, 2, 59, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 19, 2, 3, 2, 17, 2, 37, 2, 3, 2, 61, 2, 5, 2, 3, 2],
  [0, 2, 17, 2, 3, 2, 31, 2, 5, 2, 3, 2, 7, 2, 101, 2, 3, 2, 5, 2, 89, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2, 53, 2, 3, 2, 17, 2, 5, 2, 3, 2, 149, 2, 23, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 71, 2, 3, 2, 83, 2, 163, 2, 3, 2, 73, 2, 5, 2, 3, 2],
  [0, 2, 13, 2, 3, 2, 271, 2, 5, 2, 3, 2, 401, 2, 311, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 47, 2, 3, 2, 239, 2, 41, 2, 3, 2, 293, 2, 5, 2, 3, 2, 23, 2, 167, 2, 3, 2, 5, 2, 173, 2, 3, 2, 13, 2, 113, 2, 3, 2, 11, 2, 131, 2, 3, 2, 7, 2, 5, 2, 3, 2, 37, 2],
  [0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 347, 2, 37, 2, 3, 2, 281, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 199, 2, 3, 2, 5, 2, 7, 2, 3, 2, 229, 2, 19, 2, 3, 2, 79, 2, 41, 2, 3, 2, 31, 2, 5, 2, 3, 2, 151, 2, 137, 2, 3, 2, 5, 2, 263, 2, 3, 2, 13, 2, 11, 2, 3, 2],
  [0, 2, 3, 2, 59, 2, 5, 2, 3, 2, 43, 2, 7, 2, 3, 2, 5, 2, 47, 2, 3, 2, 173, 2, 383, 2, 3, 2, 89, 2, 181, 2, 3, 2, 61, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 31, 2, 3, 2, 19, 2, 7, 2, 3, 2, 127, 2, 11, 2, 3, 2, 239, 2, 5, 2, 3, 2, 79, 2, 137, 2, 3, 2, 5, 2],
  [0, 2, 5, 2, 3, 2, 73, 2, 281, 2, 3, 2, 5, 2, 43, 2, 3, 2, 19, 2, 17, 2, 3, 2, 163, 2, 431, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 79, 2, 71, 2, 3, 2, 17, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 421, 2, 127, 2, 3, 2, 5, 2, 29, 2, 3, 2, 661, 2]] : List (List ℕ)).getD i []).getD j 0

private theorem primes (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 40) :
    (start n).Prime ∧ (start n + 2*n).Prime := by
  interval_cases n
  · exact ⟨(by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5)⟩
  · exact ⟨(by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 11)⟩
  · exact ⟨(by norm_num : Nat.Prime 23), (by norm_num : Nat.Prime 29)⟩
  · exact ⟨(by norm_num : Nat.Prime 89), (by norm_num : Nat.Prime 97)⟩
  · exact ⟨(by norm_num : Nat.Prime 139), (by norm_num : Nat.Prime 149)⟩
  · exact ⟨(by norm_num : Nat.Prime 199), (by norm_num : Nat.Prime 211)⟩
  · exact ⟨(by norm_num : Nat.Prime 113), (by norm_num : Nat.Prime 127)⟩
  · exact ⟨(by norm_num : Nat.Prime 1831), (by norm_num : Nat.Prime 1847)⟩
  · exact ⟨(by norm_num : Nat.Prime 523), (by norm_num : Nat.Prime 541)⟩
  · exact ⟨(by norm_num : Nat.Prime 887), (by norm_num : Nat.Prime 907)⟩
  · exact ⟨(by norm_num : Nat.Prime 1129), (by norm_num : Nat.Prime 1151)⟩
  · exact ⟨(by norm_num : Nat.Prime 1669), (by norm_num : Nat.Prime 1693)⟩
  · exact ⟨(by norm_num : Nat.Prime 2477), (by norm_num : Nat.Prime 2503)⟩
  · exact ⟨(by norm_num : Nat.Prime 2971), (by norm_num : Nat.Prime 2999)⟩
  · exact ⟨(by norm_num : Nat.Prime 4297), (by norm_num : Nat.Prime 4327)⟩
  · exact ⟨(by norm_num : Nat.Prime 5591), (by norm_num : Nat.Prime 5623)⟩
  · exact ⟨(by norm_num : Nat.Prime 1327), (by norm_num : Nat.Prime 1361)⟩
  · exact ⟨(by norm_num : Nat.Prime 9551), (by norm_num : Nat.Prime 9587)⟩
  · exact ⟨(by norm_num : Nat.Prime 30593), (by norm_num : Nat.Prime 30631)⟩
  · exact ⟨(by norm_num : Nat.Prime 19333), (by norm_num : Nat.Prime 19373)⟩
  · exact ⟨(by norm_num : Nat.Prime 16141), (by norm_num : Nat.Prime 16183)⟩
  · exact ⟨(by norm_num : Nat.Prime 15683), (by norm_num : Nat.Prime 15727)⟩
  · exact ⟨(by norm_num : Nat.Prime 81463), (by norm_num : Nat.Prime 81509)⟩
  · exact ⟨(by norm_num : Nat.Prime 28229), (by norm_num : Nat.Prime 28277)⟩
  · exact ⟨(by norm_num : Nat.Prime 31907), (by norm_num : Nat.Prime 31957)⟩
  · exact ⟨(by norm_num : Nat.Prime 19609), (by norm_num : Nat.Prime 19661)⟩
  · exact ⟨(by norm_num : Nat.Prime 35617), (by norm_num : Nat.Prime 35671)⟩
  · exact ⟨(by norm_num : Nat.Prime 82073), (by norm_num : Nat.Prime 82129)⟩
  · exact ⟨(by norm_num : Nat.Prime 44293), (by norm_num : Nat.Prime 44351)⟩
  · exact ⟨(by norm_num : Nat.Prime 43331), (by norm_num : Nat.Prime 43391)⟩
  · exact ⟨(by norm_num : Nat.Prime 34061), (by norm_num : Nat.Prime 34123)⟩
  · exact ⟨(by norm_num : Nat.Prime 89689), (by norm_num : Nat.Prime 89753)⟩
  · exact ⟨(by norm_num : Nat.Prime 162143), (by norm_num : Nat.Prime 162209)⟩
  · exact ⟨(by norm_num : Nat.Prime 134513), (by norm_num : Nat.Prime 134581)⟩
  · exact ⟨(by norm_num : Nat.Prime 173359), (by norm_num : Nat.Prime 173429)⟩
  · exact ⟨(by norm_num : Nat.Prime 31397), (by norm_num : Nat.Prime 31469)⟩
  · exact ⟨(by norm_num : Nat.Prime 404597), (by norm_num : Nat.Prime 404671)⟩
  · exact ⟨(by norm_num : Nat.Prime 212701), (by norm_num : Nat.Prime 212777)⟩
  · exact ⟨(by norm_num : Nat.Prime 188029), (by norm_num : Nat.Prime 188107)⟩
  · exact ⟨(by norm_num : Nat.Prime 542603), (by norm_num : Nat.Prime 542683)⟩

set_option maxRecDepth 10000 in
private theorem table : ∀ i : Fin 41, 0 < i.val →
    ∀ j : Fin 80, 0 < j.val → j.val < 2*i.val → let d := divisor i.val j.val
      2 ≤ d ∧ d < start i.val+j.val ∧ (start i.val+j.val) % d = 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a038664_R1.H1 := by
  intro n lo hi
  obtain ⟨left,right⟩ := primes n lo hi
  have inside := table ⟨n,by omega⟩ lo
  refine ⟨start n, left, right, ?_⟩
  intro q hleft hright
  have offset := inside ⟨q-start n, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have sum : start n + (q-start n) = q := by omega
  rcases offset with ⟨two,small,rem⟩
  rw [sum] at small rem
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero rem) two small
