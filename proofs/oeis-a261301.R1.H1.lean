import OMAReductions.R_oeis_a261301_R1

namespace PrimeZeros
open OMA.S_oeis_a261301

private def step (k v : ℕ) := ((v:ℤ) - (v.gcd k : ℤ)).natAbs

-- Test the current value, then carry the next value forward rather than recomputing the prefix.
private def test : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len+1, k, v => decide (v = 0 → k.Prime) && test len (k+1) (step k v)

private theorem sound (len k : ℕ) (pos : 1 ≤ k) (ok : test len k (a k) = true) :
    ∀ n, k ≤ n → n < k+len → a n = 0 → n.Prime := by
  induction len generalizing k with
  | zero => intro n lo hi; omega
  | succ len ih =>
    have next : a (k+1) = step k (a k) := by rw [a, if_neg (by omega)]; rfl
    rw [test, Bool.and_eq_true, decide_eq_true_eq, ← next] at ok
    intro n lo hi zero
    by_cases same : n = k
    · subst n; exact ok.1 zero
    · exact ih (k+1) (by omega) ok.2 n (by omega) (by omega) zero

set_option maxRecDepth 15000 in
theorem verified : OMA.R_oeis_a261301_R1.H1 := by
  have ok : test 3000 1 1 = true := by decide +kernel
  intro n lo hi
  exact sound 3000 1 (by decide) ok n lo (by omega)

end PrimeZeros

theorem OMA.solution : OMA.R_oeis_a261301_R1.H1 := PrimeZeros.verified
