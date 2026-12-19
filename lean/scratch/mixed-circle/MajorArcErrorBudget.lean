import MajorArcPairBudget

namespace MixedCircle
noncomputable section

/-- A two-term error budget that reduces a model bound and a uniform
major-arc approximation error to the concrete `0.73 H` hypothesis. -/
theorem signed_of_model725_error_halfpct {n : ℕ}
    (hn : n ∈ Finset.Icc L C) {model : ℝ}
    (hmodel : model ≤ (29 / 40 : ℝ) * H)
    (herr : |coeff (arcs 105) n - model| < (1 / 200 : ℝ) * H)
    (hpair : (277000000000000 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n +
      coeff (unit \ arcs 1050) n := by
  have habs := (abs_lt.mp herr).2
  have hmajor : coeff (arcs 105) n < (73 / 100 : ℝ) * H := by
    linarith [hmodel]
  exact signed_of_model73_and_pairs277 hn hmajor hpair

end
end MixedCircle
