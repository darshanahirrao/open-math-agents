import OMAReductions.R_oeis_a402275_R1
import Mathlib.Tactic.IntervalCases

namespace PrimeClusterCertificate

def shifts : List ℕ :=
  [0, 6, 16, 22, 28, 36, 42, 52, 58, 66, 70, 78, 88, 90, 100, 108, 118]

-- Below 120 the omitted residue is checked on a finite type.
-- Above it, 119 exceeds every shift and is itself a residue.
set_option maxRecDepth 4096 in
lemma admissible (p : ℕ) (hp : p.Prime) :
    ∃ r : ℕ, r < p ∧ ∀ x ∈ shifts, x % p ≠ r := by
  by_cases h : p < 120
  · have finiteCheck : ∀ q : Fin 120, q.val.Prime →
        ∃ r : Fin q.val, ∀ x ∈ shifts, x % q.val ≠ r.val := by decide
    obtain ⟨r, hr⟩ := finiteCheck ⟨p, h⟩ hp
    exact ⟨r.val, r.isLt, hr⟩
  · refine ⟨119, by omega, ?_⟩
    intro x hx
    have bound : ∀ y ∈ shifts, y < 119 := by decide
    have := bound x hx
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

end PrimeClusterCertificate

open PrimeClusterCertificate

theorem OMA.solution : OMA.R_oeis_a402275_R1.H1 := by
  refine ⟨shifts, 0, 118, by decide, by decide, by decide, admissible, ?_, by decide⟩
  intro i hi
  have : i ≤ 15 := by change i + 1 < 17 at hi; omega
  interval_cases i <;> decide +revert
