import PrimePlusFourPairBudget
import MajorArcPairBudget
import ThreeRouteClosure

open scoped BigOperators
open Finset

namespace MixedCircle
noncomputable section

/-! A direct composition of the window sieve and the major-arc budget.

The theorem keeps the three analytic inputs visible.  The canonical
`PrimePlusFour.good` set supplies the parity bridge, while the major-arc
coefficient bound supplies the other half of the signed budget.  The minor
route remains available through `signed_of_three_route_inputs` in
`ThreeRouteClosure`.
-/
theorem signed_of_major_and_prime_plus_four
    {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hmajor : coeff (arcs 105) n < (73 / 100 : ℝ) * H)
    (hC : 644252473989810 ≤
      (MixedCircle.PrimePlusFour.good n (I.filter Nat.Prime)).card)
    (hL : |∑ p ∈ MixedCircle.PrimePlusFour.good n (I.filter Nat.Prime),
      (ArithmeticFunction.liouville (n-p) : ℝ)| ≤
      (50000000000000 : ℝ))
    (hT : ((MixedCircle.PrimePlusFour.good n (I.filter Nat.Prime)).filter
      (fun p => ArithmeticFunction.cardFactors (n-p) = 3)).card ≤
      20000000000000) :
    -(H : ℝ) / 4 <
      coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  have hpair := prime_plus_four_good_budget_instantiated hn hC hL hT
  exact signed_of_model73_and_pairs277 hn hmajor hpair

end
end MixedCircle

#print axioms MixedCircle.signed_of_major_and_prime_plus_four
