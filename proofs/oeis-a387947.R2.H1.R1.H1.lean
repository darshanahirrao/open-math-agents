import OMAReductions.R_oeis_a387947_R2_H1_R1

namespace OddPrimePairCertificates

-- For these certificates, trial division only needs to reach the square root.
local instance fastPrime (n : ℕ) : Decidable n.Prime :=
  if limit : n < 55*55 then
    decidable_of_iff (2 ≤ n ∧ ∀ k : Fin 55, 2 ≤ k.val → k.val*k.val ≤ n → ¬ k.val ∣ n) (by
      constructor
      · rintro ⟨two,test⟩
        refine Nat.prime_def_le_sqrt.mpr ⟨two, fun d lo hi => ?_⟩
        exact test ⟨d,lt_of_le_of_lt hi (Nat.sqrt_lt.mpr limit)⟩ lo (Nat.le_sqrt.mp hi)
      · intro prime
        obtain ⟨two,test⟩ := Nat.prime_def_le_sqrt.mp prime
        exact ⟨two, fun k lo hi => test k.val lo (Nat.le_sqrt.mpr hi)⟩)
  else Nat.decidablePrime n

private def rowOK (n : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  let (d, r, s) := w
  if d = 0 then decide (Nat.Prime r ∧ 2 < r ∧ r ∣ n ∧ n / r ∣ r - 2)
  else decide (1 < d ∧ 1 < n / d ∧ n = d * (n / d) ∧ r.Prime ∧ s.Prime ∧
    2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ n / d ∣ r + s - 2)

private def Outcome (n : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → 2 < p → p ∣ n → ¬ n / p ∣ p - 2) →
  ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧
    2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2

private theorem sound {n : ℕ} (w : ℕ × ℕ × ℕ) (h : rowOK n w = true) : Outcome n := by
  rcases w with ⟨d, r, s⟩
  intro test
  by_cases hd : d = 0
  · simp only [rowOK, hd, if_true, decide_eq_true_eq] at h
    exact (test r h.1 h.2.1 h.2.2.1 h.2.2.2).elim
  · simp only [rowOK, hd, if_false, decide_eq_true_eq] at h
    exact ⟨d, n / d, r, s, h⟩

private def rows0 : Array (ℕ × ℕ × ℕ) := #[(0, 101, 0), (0, 103, 0), (3, 83, 59), (0, 107, 0), (0, 109, 0), (3, 47, 29), (0, 113, 0), (5, 29, 19), (3, 43, 37), (7, 73, 31), (11, 67, 23), (0, 41, 0), (5, 41, 11), (0, 127, 0), (3, 47, 41), (0, 131, 0), (7, 67, 11), (3, 61, 31), (0, 137, 0), (0, 139, 0), (0, 47, 0), (0, 13, 0), (5, 89, 29), (3, 53, 47), (0, 149, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block0 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 0 + i.val)) (rows0[i.val]!) = true := by
  decide +kernel

private def rows1 : Array (ℕ × ℕ × ℕ) := #[(0, 151, 0), (3, 61, 43), (5, 47, 17), (0, 157, 0), (0, 53, 0), (0, 23, 0), (0, 163, 0), (3, 59, 53), (0, 167, 0), (13, 79, 53), (3, 73, 43), (0, 173, 0), (5, 41, 31), (0, 59, 0), (0, 179, 0), (0, 181, 0), (3, 71, 53), (0, 37, 0), (11, 29, 7), (3, 67, 61), (0, 191, 0), (0, 193, 0), (3, 149, 113), (0, 197, 0), (0, 199, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block1 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 1 + i.val)) (rows1[i.val]!) = true := by
  decide +kernel

private def rows2 : Array (ℕ × ℕ × ℕ) := #[(3, 83, 53), (7, 37, 23), (5, 47, 37), (3, 73, 67), (11, 61, 17), (0, 211, 0), (0, 71, 0), (5, 59, 29), (7, 53, 11), (3, 89, 59), (13, 31, 5), (0, 223, 0), (3, 79, 73), (0, 227, 0), (0, 229, 0), (3, 173, 137), (0, 233, 0), (0, 47, 0), (3, 89, 71), (0, 239, 0), (0, 241, 0), (3, 97, 67), (5, 109, 89), (13, 97, 19), (0, 83, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block2 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 2 + i.val)) (rows2[i.val]!) = true := by
  decide +kernel

private def rows3 : Array (ℕ × ℕ × ℕ) := #[(0, 251, 0), (11, 103, 37), (0, 17, 0), (0, 257, 0), (0, 37, 0), (0, 29, 0), (0, 263, 0), (5, 79, 29), (0, 89, 0), (0, 269, 0), (0, 271, 0), (3, 101, 83), (5, 71, 41), (0, 277, 0), (3, 109, 79), (0, 281, 0), (0, 283, 0), (3, 233, 149), (7, 179, 151), (17, 137, 103), (3, 107, 89), (0, 293, 0), (5, 149, 89), (3, 103, 97), (13, 37, 11)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block3 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 3 + i.val)) (rows3[i.val]!) = true := by
  decide +kernel

private def rows4 : Array (ℕ × ℕ × ℕ) := #[(7, 101, 73), (0, 101, 0), (5, 107, 17), (0, 307, 0), (3, 107, 101), (0, 311, 0), (0, 313, 0), (3, 109, 103), (0, 317, 0), (11, 41, 19), (0, 107, 0), (0, 19, 0), (5, 71, 61), (3, 113, 107), (7, 83, 13), (0, 331, 0), (3, 127, 97), (0, 67, 0), (0, 337, 0), (0, 113, 0), (11, 107, 19), (7, 71, 29), (3, 131, 101), (0, 347, 0), (0, 349, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block4 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 4 + i.val)) (rows4[i.val]!) = true := by
  decide +kernel

private def rows5 : Array (ℕ × ℕ × ℕ) := #[(3, 127, 109), (0, 353, 0), (5, 97, 47), (3, 251, 227), (0, 359, 0), (19, 229, 191), (3, 131, 113), (5, 89, 59), (0, 367, 0), (3, 139, 109), (7, 61, 47), (0, 373, 0), (3, 263, 239), (13, 43, 17), (0, 379, 0), (3, 149, 107), (0, 383, 0), (5, 83, 73), (3, 151, 109), (0, 389, 0), (17, 41, 7), (0, 131, 0), (5, 179, 139), (0, 397, 0), (3, 137, 131)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block5 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 5 + i.val)) (rows5[i.val]!) = true := by
  decide +kernel

private def rows6 : Array (ℕ × ℕ × ℕ) := #[(0, 401, 0), (13, 89, 37), (3, 163, 109), (11, 71, 5), (0, 409, 0), (0, 137, 0), (7, 67, 53), (5, 89, 79), (3, 149, 131), (0, 419, 0), (0, 421, 0), (0, 47, 0), (5, 101, 71), (7, 83, 41), (3, 293, 281), (0, 431, 0), (0, 433, 0), (3, 179, 113), (19, 43, 5), (0, 439, 0), (3, 157, 139), (0, 443, 0), (5, 269, 89), (0, 149, 0), (0, 449, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block6 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 6 + i.val)) (rows6[i.val]!) = true := by
  decide +kernel

private def rows7 : Array (ℕ × ℕ × ℕ) := #[(11, 53, 31), (3, 167, 137), (5, 137, 47), (0, 457, 0), (3, 157, 151), (0, 461, 0), (0, 463, 0), (3, 353, 269), (0, 467, 0), (7, 89, 47), (3, 167, 149), (11, 131, 43), (5, 131, 61), (3, 163, 157), (0, 479, 0), (13, 127, 23), (0, 23, 0), (0, 97, 0), (0, 487, 0), (3, 179, 149), (0, 491, 0), (17, 47, 13), (3, 181, 151), (7, 107, 37), (0, 499, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block7 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 7 + i.val)) (rows7[i.val]!) = true := by
  decide +kernel

private def rows8 : Array (ℕ × ℕ × ℕ) := #[(0, 167, 0), (0, 503, 0), (5, 107, 97), (3, 173, 167), (0, 509, 0), (7, 137, 11), (3, 181, 163), (5, 149, 59), (11, 59, 37), (0, 173, 0), (0, 521, 0), (0, 523, 0), (3, 179, 173), (17, 97, 29), (23, 139, 47), (3, 193, 163), (0, 41, 0), (0, 107, 0), (0, 179, 0), (7, 113, 43), (0, 541, 0), (3, 191, 173), (5, 239, 199), (0, 547, 0), (3, 211, 157)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block8 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 8 + i.val)) (rows8[i.val]!) = true := by
  decide +kernel

private def rows9 : Array (ℕ × ℕ × ℕ) := #[(19, 193, 41), (0, 79, 0), (3, 383, 359), (0, 557, 0), (13, 83, 5), (3, 197, 179), (0, 563, 0), (5, 139, 89), (3, 199, 181), (0, 569, 0), (0, 571, 0), (0, 191, 0), (5, 131, 101), (0, 577, 0), (3, 197, 191), (7, 251, 83), (11, 173, 41), (3, 199, 193), (0, 587, 0), (19, 151, 37), (0, 197, 0), (0, 593, 0), (5, 389, 89), (3, 227, 173), (0, 599, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block9 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 9 + i.val)) (rows9[i.val]!) = true := by
  decide +kernel

private def rows10 : Array (ℕ × ℕ × ℕ) := #[(0, 601, 0), (3, 211, 193), (5, 137, 107), (0, 607, 0), (3, 431, 383), (13, 173, 17), (0, 613, 0), (3, 233, 179), (0, 617, 0), (0, 619, 0), (3, 223, 193), (7, 97, 83), (5, 151, 101), (3, 449, 389), (17, 109, 41), (0, 631, 0), (3, 227, 197), (0, 127, 0), (7, 113, 71), (3, 229, 199), (0, 641, 0), (0, 643, 0), (3, 443, 419), (0, 647, 0), (11, 277, 79)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block10 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 10 + i.val)) (rows10[i.val]!) = true := by
  decide +kernel

private def rows11 : Array (ℕ × ℕ × ℕ) := #[(3, 239, 197), (0, 653, 0), (5, 137, 127), (3, 229, 211), (0, 659, 0), (0, 661, 0), (3, 467, 419), (5, 179, 89), (23, 53, 7), (3, 251, 197), (11, 167, 79), (0, 673, 0), (3, 229, 223), (0, 677, 0), (7, 223, 167), (0, 227, 0), (0, 683, 0), (0, 137, 0), (3, 233, 227), (13, 67, 41), (0, 691, 0), (3, 241, 223), (5, 359, 199), (17, 199, 131), (0, 233, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block11 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 11 + i.val)) (rows11[i.val]!) = true := by
  decide +kernel

private def rows12 : Array (ℕ × ℕ × ℕ) := #[(0, 701, 0), (19, 113, 37), (0, 47, 0), (7, 137, 67), (0, 709, 0), (3, 277, 199), (23, 109, 17), (5, 149, 139), (0, 239, 0), (0, 719, 0), (7, 167, 41), (3, 251, 233), (5, 191, 101), (0, 727, 0), (3, 277, 211), (17, 181, 79), (0, 733, 0), (3, 503, 479), (11, 157, 113), (0, 739, 0), (3, 257, 239), (0, 743, 0), (5, 359, 239), (0, 83, 0), (0, 107, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block12 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 12 + i.val)) (rows12[i.val]!) = true := by
  decide +kernel

private def rows13 : Array (ℕ × ℕ × ℕ) := #[(0, 751, 0), (0, 251, 0), (5, 167, 137), (0, 757, 0), (3, 257, 251), (0, 761, 0), (7, 131, 89), (3, 271, 241), (13, 73, 47), (0, 769, 0), (0, 257, 0), (0, 773, 0), (5, 181, 131), (3, 263, 257), (19, 61, 23), (11, 83, 61), (0, 29, 0), (0, 157, 0), (0, 787, 0), (0, 263, 0), (7, 149, 79), (13, 101, 23), (3, 269, 263), (0, 797, 0), (17, 347, 313)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block13 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 13 + i.val)) (rows13[i.val]!) = true := by
  decide +kernel

private def rows14 : Array (ℕ × ℕ × ℕ) := #[(3, 307, 229), (11, 107, 41), (5, 167, 157), (0, 269, 0), (0, 809, 0), (0, 811, 0), (3, 281, 263), (5, 179, 149), (19, 163, 11), (3, 277, 271), (0, 821, 0), (0, 823, 0), (3, 593, 509), (0, 827, 0), (0, 829, 0), (3, 293, 263), (7, 127, 113), (0, 167, 0), (3, 283, 277), (0, 839, 0), (29, 233, 59), (0, 281, 0), (5, 409, 269), (7, 227, 17), (3, 311, 257)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block14 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 14 + i.val)) (rows14[i.val]!) = true := by
  decide +kernel

private def rows15 : Array (ℕ × ℕ × ℕ) := #[(23, 181, 43), (0, 853, 0), (3, 331, 241), (0, 857, 0), (0, 859, 0), (3, 587, 563), (0, 863, 0), (5, 199, 149), (3, 311, 269), (0, 79, 0), (0, 67, 0), (3, 307, 277), (5, 251, 101), (0, 877, 0), (0, 293, 0), (0, 881, 0), (0, 883, 0), (3, 311, 281), (0, 887, 0), (7, 149, 107), (3, 313, 283), (19, 67, 29), (5, 449, 269), (3, 641, 557), (0, 31, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block15 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 15 + i.val)) (rows15[i.val]!) = true := by
  decide +kernel

private def rows16 : Array (ℕ × ℕ × ℕ) := #[(0, 53, 0), (3, 311, 293), (5, 197, 167), (0, 907, 0), (0, 101, 0), (0, 911, 0), (11, 139, 29), (3, 653, 569), (7, 167, 97), (0, 919, 0), (3, 347, 269), (13, 137, 7), (5, 191, 181), (3, 313, 307), (0, 929, 0), (7, 197, 71), (0, 311, 0), (5, 263, 113), (0, 937, 0), (3, 317, 311), (0, 941, 0), (23, 257, 73), (3, 349, 283), (0, 947, 0), (13, 251, 43)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block16 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 16 + i.val)) (rows16[i.val]!) = true := by
  decide +kernel

private def rows17 : Array (ℕ × ℕ × ℕ) := #[(0, 317, 0), (0, 953, 0), (5, 227, 157), (3, 347, 293), (7, 173, 103), (31, 373, 311), (3, 331, 313), (5, 239, 149), (0, 967, 0), (3, 653, 641), (0, 971, 0), (7, 307, 251), (3, 359, 293), (0, 977, 0), (11, 101, 79), (3, 349, 307), (0, 983, 0), (0, 197, 0), (3, 677, 641), (23, 199, 61), (0, 991, 0), (3, 347, 317), (5, 409, 389), (0, 997, 0), (3, 337, 331)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block17 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 17 + i.val)) (rows17[i.val]!) = true := by
  decide +kernel

private def rows18 : Array (ℕ × ℕ × ℕ) := #[(7, 151, 137), (17, 229, 127), (3, 683, 659), (19, 467, 277), (0, 1009, 0), (3, 359, 317), (0, 1013, 0), (5, 229, 179), (3, 349, 331), (0, 1019, 0), (0, 1021, 0), (3, 719, 647), (5, 281, 131), (13, 211, 107), (3, 419, 269), (0, 1031, 0), (0, 1033, 0), (3, 379, 313), (17, 113, 11), (0, 1039, 0), (0, 347, 0), (0, 149, 0), (5, 449, 389), (3, 353, 347), (0, 1049, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block18 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 18 + i.val)) (rows18[i.val]!) = true := by
  decide +kernel

private def rows19 : Array (ℕ × ℕ × ℕ) := #[(0, 1051, 0), (3, 367, 337), (5, 227, 197), (7, 173, 131), (0, 353, 0), (0, 1061, 0), (0, 1063, 0), (3, 359, 353), (11, 239, 151), (0, 1069, 0), (3, 367, 349), (29, 331, 41), (5, 241, 191), (0, 359, 0), (13, 97, 71), (23, 211, 73), (3, 431, 293), (5, 263, 173), (0, 1087, 0), (3, 379, 349), (0, 1091, 0), (0, 1093, 0), (3, 743, 719), (0, 1097, 0), (7, 179, 137)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block19 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 19 + i.val)) (rows19[i.val]!) = true := by
  decide +kernel

private def rows20 : Array (ℕ × ℕ × ℕ) := #[(3, 383, 353), (0, 1103, 0), (5, 277, 167), (3, 373, 367), (0, 1109, 0), (0, 101, 0), (3, 809, 677), (5, 269, 179), (0, 1117, 0), (3, 389, 359), (0, 59, 0), (0, 1123, 0), (3, 379, 373), (7, 197, 127), (0, 1129, 0), (3, 809, 701), (11, 137, 71), (0, 227, 0), (3, 401, 359), (17, 421, 251), (0, 163, 0), (3, 397, 367), (5, 479, 439), (31, 137, 13), (0, 383, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block20 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 20 + i.val)) (rows20[i.val]!) = true := by
  decide +kernel

private def rows21 : Array (ℕ × ℕ × ℕ) := #[(0, 1151, 0), (0, 1153, 0), (3, 389, 383), (13, 257, 101), (19, 199, 47), (3, 397, 379), (0, 1163, 0), (5, 239, 229), (0, 389, 0), (7, 419, 251), (0, 1171, 0), (3, 401, 383), (5, 281, 191), (11, 163, 53), (3, 409, 379), (0, 1181, 0), (7, 191, 149), (3, 809, 773), (0, 1187, 0), (29, 71, 13), (3, 443, 353), (0, 1193, 0), (5, 509, 449), (3, 421, 379), (11, 241, 197)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block21 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 21 + i.val)) (rows21[i.val]!) = true := by
  decide +kernel

private def rows22 : Array (ℕ × ℕ × ℕ) := #[(0, 1201, 0), (0, 401, 0), (5, 257, 227), (17, 367, 61), (3, 419, 389), (7, 181, 167), (0, 1213, 0), (3, 433, 379), (0, 1217, 0), (23, 397, 29), (3, 821, 809), (0, 1223, 0), (5, 251, 241), (3, 419, 401), (0, 1229, 0), (0, 1231, 0), (0, 137, 0), (5, 263, 233), (0, 1237, 0), (3, 857, 797), (17, 181, 113), (11, 191, 37), (3, 431, 401), (29, 419, 13), (0, 1249, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block22 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 22 + i.val)) (rows22[i.val]!) = true := by
  decide +kernel

private def rows23 : Array (ℕ × ℕ × ℕ) := #[(3, 439, 397), (7, 229, 131), (5, 277, 227), (0, 419, 0), (0, 1259, 0), (13, 137, 59), (3, 443, 401), (5, 269, 239), (7, 419, 307), (3, 439, 409), (31, 73, 11), (19, 173, 97), (3, 863, 839), (0, 1277, 0), (0, 1279, 0), (3, 467, 389), (0, 1283, 0), (0, 257, 0), (3, 439, 421), (0, 1289, 0), (0, 1291, 0), (0, 431, 0), (0, 37, 0), (0, 1297, 0), (3, 449, 419)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block23 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 23 + i.val)) (rows23[i.val]!) = true := by
  decide +kernel

private def rows24 : Array (ℕ × ℕ × ℕ) := #[(0, 1301, 0), (0, 1303, 0), (3, 439, 433), (0, 1307, 0), (7, 293, 83), (3, 887, 863), (13, 167, 37), (5, 349, 179), (3, 449, 431), (0, 1319, 0), (0, 1321, 0), (3, 463, 421), (5, 281, 251), (0, 1327, 0), (0, 443, 0), (11, 397, 331), (31, 223, 37), (3, 449, 443), (0, 191, 0), (13, 233, 181), (3, 457, 439), (17, 131, 29), (5, 569, 509), (0, 449, 0), (19, 257, 29)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block24 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 24 + i.val)) (rows24[i.val]!) = true := by
  decide +kernel

private def rows25 : Array (ℕ × ℕ × ℕ) := #[(7, 257, 131), (3, 461, 443), (5, 317, 227), (23, 83, 37), (3, 487, 421), (0, 1361, 0), (29, 457, 109), (3, 941, 881), (0, 1367, 0), (37, 223, 149), (3, 467, 449), (0, 1373, 0), (5, 281, 271), (3, 463, 457), (7, 233, 163), (0, 1381, 0), (0, 461, 0), (0, 277, 0), (19, 131, 17), (3, 467, 461), (13, 173, 43), (7, 263, 137), (3, 499, 433), (11, 227, 29), (0, 1399, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block25 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 25 + i.val)) (rows25[i.val]!) = true := by
  decide +kernel

private def rows26 : Array (ℕ × ℕ × ℕ) := #[(0, 467, 0), (23, 383, 107), (5, 307, 257), (3, 479, 461), (0, 1409, 0), (17, 101, 67), (3, 487, 457), (5, 389, 179), (13, 149, 71), (3, 953, 941), (7, 211, 197), (0, 1423, 0), (3, 491, 461), (0, 1427, 0), (0, 1429, 0), (3, 499, 457), (0, 1433, 0), (5, 293, 283), (0, 479, 0), (0, 1439, 0), (11, 547, 503), (3, 503, 461), (5, 659, 499), (0, 1447, 0), (3, 547, 421)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block26 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 26 + i.val)) (rows26[i.val]!) = true := by
  decide +kernel

private def rows27 : Array (ℕ × ℕ × ℕ) := #[(0, 1451, 0), (0, 1453, 0), (3, 1013, 929), (31, 79, 17), (0, 1459, 0), (3, 509, 467), (7, 587, 251), (5, 349, 239), (3, 523, 457), (13, 127, 101), (0, 1471, 0), (0, 491, 0), (5, 311, 281), (7, 233, 191), (3, 509, 479), (0, 1481, 0), (0, 1483, 0), (3, 571, 421), (0, 1487, 0), (0, 1489, 0), (3, 1013, 977), (0, 1493, 0), (5, 719, 479), (3, 509, 491), (0, 1499, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block27 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 27 + i.val)) (rows27[i.val]!) = true := by
  decide +kernel

private def rows28 : Array (ℕ × ℕ × ℕ) := #[(19, 137, 23), (3, 541, 463), (5, 347, 257), (11, 149, 127), (0, 503, 0), (0, 1511, 0), (17, 107, 73), (3, 509, 503), (37, 79, 5), (7, 239, 197), (3, 577, 439), (0, 1523, 0), (5, 331, 281), (0, 509, 0), (11, 173, 107), (0, 1531, 0), (3, 521, 503), (0, 307, 0), (29, 353, 179), (3, 541, 487), (23, 181, 89), (0, 1543, 0), (3, 1049, 1013), (7, 271, 173), (0, 1549, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block28 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 28 + i.val)) (rows28[i.val]!) = true := by
  decide +kernel

private def rows29 : Array (ℕ × ℕ × ℕ) := #[(3, 557, 479), (0, 1553, 0), (5, 317, 307), (0, 173, 0), (0, 1559, 0), (7, 461, 433), (0, 521, 0), (5, 359, 269), (0, 1567, 0), (3, 557, 491), (0, 1571, 0), (11, 199, 89), (3, 613, 439), (19, 281, 53), (0, 1579, 0), (3, 1061, 1049), (0, 1583, 0), (0, 317, 0), (3, 557, 503), (7, 263, 193), (37, 241, 19), (3, 541, 523), (5, 659, 619), (0, 1597, 0), (0, 41, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block29 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 29 + i.val)) (rows29[i.val]!) = true := by
  decide +kernel

private def rows30 : Array (ℕ × ℕ × ℕ) := #[(0, 1601, 0), (7, 293, 167), (0, 107, 0), (0, 1607, 0), (0, 1609, 0), (3, 577, 499), (0, 1613, 0), (5, 379, 269), (3, 1097, 1061), (0, 1619, 0), (0, 1621, 0), (3, 563, 521), (5, 401, 251), (0, 1627, 0), (3, 547, 541), (0, 233, 0), (0, 71, 0), (3, 1151, 1031), (0, 1637, 0), (11, 227, 73), (3, 587, 509), (31, 337, 89), (5, 719, 599), (3, 577, 523), (17, 149, 47)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block30 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 30 + i.val)) (rows30[i.val]!) = true := by
  decide +kernel

private def rows31 : Array (ℕ × ℕ × ℕ) := #[(13, 167, 89), (3, 1109, 1097), (5, 347, 317), (0, 1657, 0), (3, 587, 521), (11, 251, 53), (0, 1663, 0), (3, 571, 541), (0, 1667, 0), (0, 1669, 0), (0, 557, 0), (7, 317, 163), (5, 401, 271), (3, 563, 557), (23, 193, 101), (41, 739, 83), (3, 577, 547), (0, 337, 0), (7, 347, 137), (0, 563, 0), (19, 109, 71), (0, 1693, 0), (3, 569, 563), (0, 1697, 0), (0, 1699, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block31 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 31 + i.val)) (rows31[i.val]!) = true := by
  decide +kernel

private def rows32 : Array (ℕ × ℕ × ℕ) := #[(3, 613, 523), (13, 197, 67), (5, 347, 337), (0, 569, 0), (0, 1709, 0), (29, 89, 31), (3, 587, 557), (5, 419, 269), (17, 457, 151), (0, 191, 0), (0, 1721, 0), (0, 1723, 0), (3, 1193, 1109), (11, 257, 59), (7, 269, 227), (3, 587, 569), (0, 1733, 0), (0, 347, 0), (3, 613, 547), (37, 337, 41), (0, 1741, 0), (3, 1217, 1109), (5, 739, 659), (0, 1747, 0), (3, 599, 569)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block32 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 32 + i.val)) (rows32[i.val]!) = true := by
  decide +kernel

private def rows33 : Array (ℕ × ℕ × ℕ) := #[(17, 241, 173), (0, 1753, 0), (3, 601, 571), (7, 587, 419), (0, 1759, 0), (0, 587, 0), (0, 43, 0), (5, 359, 349), (3, 593, 587), (29, 239, 7), (7, 317, 191), (3, 607, 577), (5, 401, 311), (0, 1777, 0), (0, 593, 0), (13, 229, 47), (0, 1783, 0), (3, 599, 593), (0, 1787, 0), (0, 1789, 0), (3, 619, 577), (11, 197, 131), (5, 839, 599), (0, 599, 0), (7, 293, 223)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block33 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 33 + i.val)) (rows33[i.val]!) = true := by
  decide +kernel

private def rows34 : Array (ℕ × ℕ × ℕ) := #[(0, 1801, 0), (3, 617, 587), (5, 467, 257), (13, 179, 101), (3, 607, 601), (0, 1811, 0), (7, 281, 239), (3, 1229, 1193), (23, 149, 11), (17, 193, 23), (3, 617, 599), (0, 1823, 0), (5, 401, 331), (3, 613, 607), (31, 631, 197), (0, 1831, 0), (3, 1229, 1217), (0, 367, 0), (0, 167, 0), (3, 641, 587), (7, 271, 257), (0, 97, 0), (3, 619, 613), (0, 1847, 0), (43, 431, 173)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block34 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 34 + i.val)) (rows34[i.val]!) = true := by
  decide +kernel

private def rows35 : Array (ℕ × ℕ × ℕ) := #[(0, 617, 0), (17, 379, 277), (5, 397, 347), (3, 641, 599), (11, 269, 71), (0, 1861, 0), (3, 631, 613), (5, 389, 359), (0, 1867, 0), (3, 1277, 1217), (0, 1871, 0), (0, 1873, 0), (3, 653, 599), (0, 1877, 0), (0, 1879, 0), (3, 643, 613), (7, 277, 263), (5, 383, 373), (3, 1289, 1229), (0, 1889, 0), (31, 431, 59), (3, 647, 617), (5, 809, 709), (7, 293, 251), (3, 661, 607)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block35 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 35 + i.val)) (rows35[i.val]!) = true := by
  decide +kernel

private def rows36 : Array (ℕ × ℕ × ℕ) := #[(0, 1901, 0), (11, 251, 97), (3, 1283, 1259), (0, 1907, 0), (23, 107, 61), (3, 659, 617), (0, 1913, 0), (5, 389, 379), (3, 661, 619), (19, 197, 7), (17, 131, 97), (0, 641, 0), (5, 461, 311), (41, 89, 7), (3, 647, 641), (0, 1931, 0), (0, 1933, 0), (3, 661, 631), (13, 163, 137), (7, 383, 173), (0, 647, 0), (29, 251, 19), (5, 839, 719), (3, 653, 647), (0, 1949, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block36 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 36 + i.val)) (rows36[i.val]!) = true := by
  decide +kernel

private def rows37 : Array (ℕ × ℕ × ℕ) := #[(0, 1951, 0), (3, 661, 643), (5, 467, 317), (19, 283, 131), (0, 653, 0), (37, 541, 97), (13, 191, 113), (3, 659, 653), (7, 331, 233), (11, 257, 103), (3, 673, 643), (0, 1973, 0), (5, 461, 331), (0, 659, 0), (0, 1979, 0), (7, 389, 179), (3, 677, 647), (0, 397, 0), (0, 1987, 0), (3, 709, 619), (11, 281, 83), (0, 1993, 0), (3, 1361, 1301), (0, 1997, 0), (0, 1999, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block37 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 37 + i.val)) (rows37[i.val]!) = true := by
  decide +kernel

private def rows38 : Array (ℕ × ℕ × ℕ) := #[(3, 677, 659), (0, 2003, 0), (5, 457, 347), (3, 709, 631), (7, 337, 239), (0, 2011, 0), (3, 1367, 1319), (5, 419, 389), (0, 2017, 0), (3, 701, 647), (43, 271, 13), (7, 311, 269), (3, 691, 661), (0, 2027, 0), (0, 2029, 0), (0, 677, 0), (19, 127, 89), (5, 433, 383), (3, 683, 677), (0, 2039, 0), (13, 367, 263), (0, 227, 0), (5, 829, 809), (23, 113, 67), (0, 683, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block38 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 38 + i.val)) (rows38[i.val]!) = true := by
  decide +kernel

private def rows39 : Array (ℕ × ℕ × ℕ) := #[(7, 881, 293), (0, 2053, 0), (0, 137, 0), (11, 353, 23), (29, 101, 43), (3, 733, 643), (0, 2063, 0), (5, 419, 409), (3, 1439, 1319), (0, 2069, 0), (19, 167, 53), (3, 701, 683), (5, 431, 401), (31, 197, 73), (3, 727, 661), (0, 2081, 0), (0, 2083, 0), (3, 1409, 1373), (0, 2087, 0), (0, 2089, 0), (3, 719, 677), (7, 307, 293), (5, 1019, 659), (3, 709, 691), (0, 2099, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block39 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 39 + i.val)) (rows39[i.val]!) = true := by
  decide +kernel

private def rows40 : Array (ℕ × ℕ × ℕ) := #[(11, 313, 71), (0, 701, 0), (5, 587, 257), (7, 491, 113), (3, 761, 647), (0, 2111, 0), (0, 2113, 0), (0, 47, 0), (29, 263, 31), (13, 281, 47), (3, 1511, 1319), (11, 359, 29), (5, 431, 421), (3, 719, 701), (0, 2129, 0), (0, 2131, 0), (3, 733, 691), (5, 503, 353), (0, 2137, 0), (3, 1481, 1373), (0, 2141, 0), (0, 2143, 0), (3, 773, 659), (19, 397, 283), (7, 643, 587)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block40 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 40 + i.val)) (rows40[i.val]!) = true := by
  decide +kernel

private def rows41 : Array (ℕ × ℕ × ℕ) := #[(3, 727, 709), (0, 2153, 0), (5, 467, 397), (0, 719, 0), (17, 433, 331), (0, 2161, 0), (3, 743, 701), (5, 449, 419), (11, 593, 197), (3, 739, 709), (13, 233, 103), (41, 283, 37), (3, 1493, 1409), (7, 347, 277), (0, 2179, 0), (3, 773, 683), (37, 97, 23), (5, 443, 433), (3, 733, 727), (11, 233, 167), (7, 461, 167), (3, 1487, 1439), (5, 919, 839), (13, 521, 157), (3, 809, 659)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block41 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 41 + i.val)) (rows41[i.val]!) = true := by
  decide +kernel

private def rows42 : Array (ℕ × ℕ × ℕ) := #[(31, 103, 41), (0, 2203, 0), (3, 739, 733), (0, 2207, 0), (47, 659, 283), (3, 1499, 1451), (0, 2213, 0), (5, 449, 439), (3, 761, 719), (0, 317, 0), (0, 2221, 0), (3, 751, 733), (5, 461, 431), (17, 251, 13), (0, 743, 0), (23, 167, 29), (7, 383, 257), (3, 773, 719), (0, 2237, 0), (0, 2239, 0), (0, 83, 0), (0, 2243, 0), (5, 1229, 569), (0, 107, 0), (13, 239, 109)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block42 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 42 + i.val)) (rows42[i.val]!) = true := by
  decide +kernel

private def rows43 : Array (ℕ × ℕ × ℕ) := #[(0, 2251, 0), (3, 761, 743), (5, 557, 347), (37, 467, 23), (3, 757, 751), (7, 331, 317), (31, 271, 23), (3, 1523, 1499), (0, 2267, 0), (0, 2269, 0), (3, 773, 743), (0, 2273, 0), (5, 491, 421), (3, 769, 751), (43, 97, 11), (0, 2281, 0), (0, 761, 0), (0, 457, 0), (0, 2287, 0), (3, 809, 719), (29, 541, 251), (0, 2293, 0), (3, 823, 709), (0, 2297, 0), (11, 331, 89)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block43 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 43 + i.val)) (rows43[i.val]!) = true := by
  decide +kernel

private def rows44 : Array (ℕ × ℕ × ℕ) := #[(3, 1559, 1511), (7, 379, 281), (5, 467, 457), (3, 797, 743), (0, 2309, 0), (0, 2311, 0), (3, 787, 757), (5, 479, 449), (0, 331, 0), (0, 773, 0), (0, 211, 0), (23, 727, 83), (3, 809, 743), (13, 193, 167), (17, 223, 53), (3, 787, 769), (0, 2333, 0), (0, 467, 0), (3, 1607, 1511), (0, 2339, 0), (0, 2341, 0), (3, 821, 743), (5, 1019, 859), (0, 2347, 0), (3, 811, 757)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block44 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 44 + i.val)) (rows44[i.val]!) = true := by
  decide +kernel

private def rows45 : Array (ℕ × ℕ × ℕ) := #[(0, 2351, 0), (13, 389, 337), (3, 1583, 1559), (0, 2357, 0), (7, 359, 317), (3, 857, 719), (17, 191, 89), (5, 499, 449), (0, 263, 0), (23, 379, 241), (0, 2371, 0), (3, 1607, 1559), (5, 491, 461), (0, 2377, 0), (3, 827, 761), (0, 2381, 0), (0, 2383, 0), (3, 823, 769), (7, 433, 251), (0, 2389, 0), (0, 797, 0), (0, 2393, 0), (5, 1109, 809), (3, 827, 773), (0, 2399, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block45 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 45 + i.val)) (rows45[i.val]!) = true := by
  decide +kernel

private def rows46 : Array (ℕ × ℕ × ℕ) := #[(7, 449, 239), (3, 853, 751), (5, 617, 347), (29, 337, 163), (3, 1613, 1601), (0, 2411, 0), (19, 331, 179), (3, 839, 773), (0, 2417, 0), (41, 101, 19), (3, 829, 787), (0, 2423, 0), (5, 541, 431), (0, 809, 0), (7, 383, 313), (11, 233, 211), (3, 827, 797), (0, 487, 0), (0, 2437, 0), (3, 859, 769), (0, 2441, 0), (7, 797, 601), (3, 1709, 1553), (0, 2447, 0), (31, 503, 131)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block46 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 46 + i.val)) (rows46[i.val]!) = true := by
  decide +kernel

private def rows47 : Array (ℕ × ℕ × ℕ) := #[(3, 827, 809), (11, 257, 191), (5, 587, 397), (3, 829, 811), (0, 2459, 0), (23, 521, 337), (0, 821, 0), (5, 509, 479), (0, 2467, 0), (3, 827, 821), (7, 431, 277), (0, 2473, 0), (3, 829, 823), (0, 2477, 0), (37, 491, 47), (0, 827, 0), (13, 257, 127), (5, 563, 433), (3, 839, 821), (19, 151, 113), (47, 101, 7), (3, 853, 811), (5, 1069, 929), (11, 283, 173), (3, 1697, 1637)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block47 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 47 + i.val)) (rows47[i.val]!) = true := by
  decide +kernel

private def rows48 : Array (ℕ × ℕ × ℕ) := #[(41, 307, 61), (0, 2503, 0), (0, 167, 0), (23, 179, 41), (13, 491, 283), (3, 853, 823), (0, 359, 0), (5, 509, 499), (0, 839, 0), (11, 263, 197), (0, 2521, 0), (3, 857, 827), (5, 521, 491), (7, 467, 257), (0, 281, 0), (0, 2531, 0), (17, 269, 31), (3, 1811, 1571), (43, 103, 17), (0, 2539, 0), (3, 857, 839), (0, 2543, 0), (5, 1109, 929), (3, 877, 823), (0, 2549, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block48 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 48 + i.val)) (rows48[i.val]!) = true := by
  decide +kernel

private def rows49 : Array (ℕ × ℕ × ℕ) := #[(0, 2551, 0), (3, 1709, 1697), (5, 557, 467), (0, 2557, 0), (3, 881, 827), (0, 197, 0), (0, 233, 0), (3, 859, 853), (17, 337, 269), (7, 389, 347), (0, 857, 0), (31, 643, 23), (5, 541, 491), (3, 863, 857), (0, 2579, 0), (0, 89, 0), (3, 937, 787), (5, 593, 443), (13, 317, 83), (0, 863, 0), (0, 2591, 0), (0, 2593, 0), (3, 911, 821), (7, 463, 281), (23, 409, 271)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block49 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 49 + i.val)) (rows49[i.val]!) = true := by
  decide +kernel

private def rows50 : Array (ℕ × ℕ × ℕ) := #[(3, 877, 859), (19, 233, 43), (5, 557, 487), (3, 1811, 1667), (0, 2609, 0), (0, 373, 0), (3, 881, 863), (5, 569, 479), (0, 2617, 0), (3, 919, 829), (0, 2621, 0), (43, 349, 263), (3, 1889, 1613), (37, 359, 211), (11, 251, 229), (3, 929, 827), (0, 2633, 0), (5, 593, 463), (3, 883, 877), (7, 1049, 461), (19, 197, 83), (0, 881, 0), (5, 1069, 1049), (0, 2647, 0), (3, 887, 881)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block50 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 50 + i.val)) (rows50[i.val]!) = true := by
  decide +kernel

private def rows51 : Array (ℕ × ℕ × ℕ) := #[(11, 593, 373), (7, 401, 359), (3, 919, 853), (0, 2657, 0), (0, 2659, 0), (0, 887, 0), (0, 2663, 0), (5, 569, 499), (3, 941, 839), (17, 311, 5), (0, 2671, 0), (3, 907, 877), (5, 641, 431), (0, 2677, 0), (3, 1877, 1697), (7, 419, 349), (0, 2683, 0), (3, 911, 881), (0, 2687, 0), (0, 2689, 0), (3, 919, 877), (0, 2693, 0), (5, 1109, 1049), (3, 1811, 1787), (0, 2699, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block51 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 51 + i.val)) (rows51[i.val]!) = true := by
  decide +kernel

private def rows52 : Array (ℕ × ℕ × ℕ) := #[(37, 331, 109), (0, 53, 0), (5, 617, 467), (0, 2707, 0), (3, 997, 811), (0, 2711, 0), (0, 2713, 0), (3, 1889, 1733), (11, 347, 149), (0, 2719, 0), (3, 929, 887), (7, 397, 383), (5, 571, 521), (3, 937, 883), (0, 2729, 0), (0, 2731, 0), (0, 911, 0), (0, 547, 0), (7, 797, 769), (3, 941, 887), (0, 2741, 0), (13, 251, 173), (3, 1009, 823), (41, 541, 131), (0, 2749, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block52 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 52 + i.val)) (rows52[i.val]!) = true := by
  decide +kernel

private def rows53 : Array (ℕ × ℕ × ℕ) := #[(3, 1847, 1823), (0, 2753, 0), (5, 557, 547), (3, 929, 911), (31, 907, 163), (11, 263, 241), (3, 937, 907), (5, 599, 509), (0, 2767, 0), (3, 1871, 1823), (17, 317, 11), (47, 107, 13), (3, 941, 911), (0, 2777, 0), (7, 503, 293), (3, 937, 919), (11, 419, 89), (0, 557, 0), (0, 929, 0), (0, 2789, 0), (0, 2791, 0), (3, 953, 911), (5, 1129, 1109), (0, 2797, 0), (3, 991, 877)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block53 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 53 + i.val)) (rows53[i.val]!) = true := by
  decide +kernel

private def rows54 : Array (ℕ × ℕ × ℕ) := #[(0, 2801, 0), (0, 2803, 0), (3, 1931, 1811), (0, 401, 0), (53, 743, 107), (3, 947, 929), (29, 311, 79), (5, 619, 509), (3, 997, 883), (0, 2819, 0), (7, 677, 131), (0, 941, 0), (5, 641, 491), (11, 379, 137), (3, 947, 941), (19, 283, 17), (0, 2833, 0), (3, 1009, 883), (0, 2837, 0), (17, 641, 29), (0, 947, 0), (0, 2843, 0), (5, 1229, 1049), (3, 953, 947), (7, 443, 373)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block54 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 54 + i.val)) (rows54[i.val]!) = true := by
  decide +kernel

private def rows55 : Array (ℕ × ℕ × ℕ) := #[(0, 2851, 0), (0, 317, 0), (5, 587, 557), (0, 2857, 0), (0, 953, 0), (0, 2861, 0), (7, 431, 389), (3, 971, 941), (47, 541, 71), (19, 379, 227), (3, 997, 919), (13, 313, 131), (5, 631, 521), (3, 1931, 1907), (0, 2879, 0), (43, 331, 73), (3, 971, 953), (0, 577, 0), (0, 2887, 0), (3, 991, 937), (7, 449, 379), (11, 593, 461), (3, 1949, 1913), (0, 2897, 0), (0, 223, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block55 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 55 + i.val)) (rows55[i.val]!) = true := by
  decide +kernel

private def rows56 : Array (ℕ × ℕ × ℕ) := #[(3, 983, 953), (0, 2903, 0), (5, 587, 577), (3, 1021, 919), (0, 2909, 0), (41, 113, 31), (0, 971, 0), (5, 599, 569), (0, 2917, 0), (3, 977, 971), (23, 197, 59), (37, 307, 11), (3, 1033, 919), (0, 2927, 0), (29, 131, 73), (0, 977, 0), (7, 881, 797), (0, 587, 0), (3, 983, 977), (0, 2939, 0), (17, 191, 157), (3, 997, 967), (5, 1229, 1129), (7, 443, 401), (0, 983, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block56 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 56 + i.val)) (rows56[i.val]!) = true := by
  decide +kernel

private def rows57 : Array (ℕ × ℕ × ℕ) := #[(13, 293, 163), (0, 2953, 0), (0, 197, 0), (0, 2957, 0), (11, 347, 193), (3, 1009, 967), (0, 2963, 0), (5, 619, 569), (3, 2027, 1931), (0, 2969, 0), (0, 2971, 0), (3, 1013, 971), (5, 701, 491), (13, 269, 191), (3, 997, 991), (11, 503, 41), (19, 353, 277), (3, 2003, 1979), (29, 191, 17), (7, 617, 239), (3, 1013, 983), (41, 653, 79), (5, 1289, 1109), (3, 1009, 991), (0, 2999, 0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block57 : ∀ i : Fin 25, rowOK (101 + 2 * (25 * 57 + i.val)) (rows57[i.val]!) = true := by
  decide +kernel

private theorem allBlocks (b : ℕ) (hb : b < 58) (i : Fin 25) :
    Outcome (101 + 2 * (25 * b + i.val)) := by
  interval_cases b
  · exact sound _ (block0 i)
  · exact sound _ (block1 i)
  · exact sound _ (block2 i)
  · exact sound _ (block3 i)
  · exact sound _ (block4 i)
  · exact sound _ (block5 i)
  · exact sound _ (block6 i)
  · exact sound _ (block7 i)
  · exact sound _ (block8 i)
  · exact sound _ (block9 i)
  · exact sound _ (block10 i)
  · exact sound _ (block11 i)
  · exact sound _ (block12 i)
  · exact sound _ (block13 i)
  · exact sound _ (block14 i)
  · exact sound _ (block15 i)
  · exact sound _ (block16 i)
  · exact sound _ (block17 i)
  · exact sound _ (block18 i)
  · exact sound _ (block19 i)
  · exact sound _ (block20 i)
  · exact sound _ (block21 i)
  · exact sound _ (block22 i)
  · exact sound _ (block23 i)
  · exact sound _ (block24 i)
  · exact sound _ (block25 i)
  · exact sound _ (block26 i)
  · exact sound _ (block27 i)
  · exact sound _ (block28 i)
  · exact sound _ (block29 i)
  · exact sound _ (block30 i)
  · exact sound _ (block31 i)
  · exact sound _ (block32 i)
  · exact sound _ (block33 i)
  · exact sound _ (block34 i)
  · exact sound _ (block35 i)
  · exact sound _ (block36 i)
  · exact sound _ (block37 i)
  · exact sound _ (block38 i)
  · exact sound _ (block39 i)
  · exact sound _ (block40 i)
  · exact sound _ (block41 i)
  · exact sound _ (block42 i)
  · exact sound _ (block43 i)
  · exact sound _ (block44 i)
  · exact sound _ (block45 i)
  · exact sound _ (block46 i)
  · exact sound _ (block47 i)
  · exact sound _ (block48 i)
  · exact sound _ (block49 i)
  · exact sound _ (block50 i)
  · exact sound _ (block51 i)
  · exact sound _ (block52 i)
  · exact sound _ (block53 i)
  · exact sound _ (block54 i)
  · exact sound _ (block55 i)
  · exact sound _ (block56 i)
  · exact sound _ (block57 i)

end OddPrimePairCertificates

theorem OMA.solution : OMA.R_oeis_a387947_R2_H1_R1.H1 := by
  intro n hn hodd test ht
  let k := (n - 101) / 2
  let i : Fin 25 := ⟨k % 25, Nat.mod_lt _ (by decide)⟩
  have bnd : k / 25 < 58 := by dsimp [k]; omega
  have eq : 101 + 2 * (25 * (k / 25) + i.val) = n := by
    obtain ⟨u, hu⟩ := hodd
    dsimp [i, k]
    omega
  have cert := OddPrimePairCertificates.allBlocks (k / 25) bnd i
  rw [eq] at cert
  exact cert test
