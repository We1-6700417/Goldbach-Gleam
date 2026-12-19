import Mathlib

namespace Conjectures.Goldbach

def MinimalPair (n p q : ℕ) : Prop :=
  p + q = n ∧ Nat.Prime p ∧ Nat.Prime q ∧
    ∀ r : ℕ, Nat.Prime r → r < p → ¬ Nat.Prime (n - r)

def InFirstWindow (H p : ℕ) : Prop := H / 2 < p ∧ p ≤ H

theorem minimal_pair_outside_window :
    MinimalPair 6 3 3 ∧ ¬ InFirstWindow (10^18) 3 := by
  constructor
  · refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    intro r hr hlt hprime
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hcases with h0 | hrest
    · subst r
      norm_num at hr
    · rcases hrest with h1 | h2
      · subst r
        norm_num at hr
      · subst r
        norm_num at hprime
  · norm_num [InFirstWindow]

/-- A minimal-partition output contains no lower bound forcing membership in the high window. -/
theorem minimal_output_does_not_imply_window :
    ∃ n p q : ℕ, MinimalPair n p q ∧ ¬ InFirstWindow (10^18) p := by
  exact ⟨6, 3, 3, minimal_pair_outside_window.1, minimal_pair_outside_window.2⟩

end Conjectures.Goldbach
