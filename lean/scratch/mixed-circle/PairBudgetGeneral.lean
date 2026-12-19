import MixedOrthogonality

namespace MixedCircle
noncomputable section

/-! A parameterized version of the pointwise bridge.  It records the exact
    budget that a future major-arc upper bound and window-pair lower bound must
    satisfy together. -/
theorem signed_of_joint_budget {n : ℕ}
    (hn : n ∈ Finset.Icc L C) {A P : ℝ}
    (hmajor : coeff (arcs 105) n < A)
    (hpair : P ≤ ((pairs n).card : ℝ))
    (hbudget : A - (H : ℝ) / 4 < (1737.08 : ℝ) * P) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n +
      coeff (unit \ arcs 1050) n := by
  apply (count_thresholds hn).1
  calc
    coeff (arcs 105) n - (H : ℝ) / 4 < A - (H : ℝ) / 4 := by linarith
    _ < (1737.08 : ℝ) * P := hbudget
    _ ≤ (1737.08 : ℝ) * ((pairs n).card : ℝ) := by
      gcongr

end
end MixedCircle
