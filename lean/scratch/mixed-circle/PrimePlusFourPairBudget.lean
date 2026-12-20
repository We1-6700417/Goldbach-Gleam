import FourFactorParityBridge
import MixedOrthogonality
import MajorArcPairBudget

open scoped BigOperators
open Finset

namespace MixedCircle
noncomputable section

/-- A one-sided parity bridge for a candidate set whose first coordinate is
already prime.  It is the exact interface needed to turn the PrimePlusFour
sieve into a genuine window prime-pair count. -/
theorem prime_plus_four_pair_budget
    {S : Finset ℕ} {n : ℕ}
    (hS : ∀ p ∈ S,
      p ∈ I.filter Nat.Prime ∧ 1 < n-p ∧
        ArithmeticFunction.cardFactors (n-p) ≤ 4)
    {C L T : ℕ}
    (hC : C ≤ S.card)
    (hL : |∑ p ∈ S, (ArithmeticFunction.liouville (n-p) : ℝ)| ≤ (L : ℝ))
    (hT : (S.filter
      (fun p => ArithmeticFunction.cardFactors (n-p) = 3)).card ≤ T)
    : (((C : ℝ) - L - 2*T) / 2 : ℝ) ≤ ((pairs n).card : ℝ) := by
  have hS' : ∀ p ∈ S, 1 < n-p ∧
      ArithmeticFunction.cardFactors (n-p) ≤ 4 := by
    intro p hp
    exact (hS p hp).2
  have hT' : ((S.filter
      (fun p => ArithmeticFunction.cardFactors (n-p) = 3)).card : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast hT
  have hcount := MixedCircle.Wheel.FourWindow.four_factor_prime_count_lower
    S n hS' (C := C) (L := L) (T := T) hC hL hT'
  have hsub : S.filter (fun p => Nat.Prime (n-p)) ⊆ pairs n := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hs := hS p hp'.1
    exact Finset.mem_filter.mpr ⟨hs.1, hp'.2⟩
  have hcard : ((S.filter (fun p => Nat.Prime (n-p))).card : ℝ) ≤
      ((pairs n).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcount.trans hcard

/-- The PrimePlusFour count from the paper would close the 0.73H branch if
its remaining Liouville and three-factor losses total less than 9e13. -/
theorem prime_plus_four_numeric_budget :
    ((644252473989810 : ℝ) - 50000000000000 -
      20000000000000) / 2 ≥ 277000000000000 := by
  norm_num

end
end MixedCircle

#print axioms MixedCircle.prime_plus_four_pair_budget
#print axioms MixedCircle.prime_plus_four_numeric_budget
