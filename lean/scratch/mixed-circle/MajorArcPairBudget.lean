import PairBudgetGeneral

namespace MixedCircle
noncomputable section

/-- A concrete joint budget at a 0.73 H major-arc upper bound.  The pair
threshold is deliberately independent of the earlier 143920000000000
threshold and matches the corrected continuous-model scale. -/
theorem signed_of_model73_and_pairs277 {n : ℕ}
    (hn : n ∈ Finset.Icc L C)
    (hmajor : coeff (arcs 105) n < (73 / 100 : ℝ) * H)
    (hpair : (277000000000000 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n +
      coeff (unit \ arcs 1050) n := by
  apply signed_of_joint_budget hn
    (A := (73 / 100 : ℝ) * H) (P := (277000000000000 : ℝ)) hmajor hpair
  norm_num [H]

/-- General arithmetic form of the required pair count when the major
coefficient is bounded by `alpha H`, with `alpha > 1/4`. -/
theorem pair_threshold_of_major_fraction {α P : ℝ}
    (hα : α < 1)
    (hP : (α - 1 / 4 : ℝ) * (H : ℝ) < (1737.08 : ℝ) * P) :
    (α : ℝ) * H - H / 4 < (1737.08 : ℝ) * P := by
  linarith

end
end MixedCircle
