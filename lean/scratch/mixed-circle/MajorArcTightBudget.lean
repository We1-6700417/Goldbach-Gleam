import PairBudgetGeneral
namespace MixedCircle
noncomputable section

/-- Tightened empty-residue-class budget using the paper's rounded major-arc
upper bound 1.148820 H.  The required pair count is rounded upward only
once, at 517432e12, improving the previous 1.149 H certificate. -/
theorem signed_of_class_none_tight
    {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hmajor : coeff (arcs 105) n < (1148820 / 1000000 : ℝ) * H)
    (hpair : (517432000000000 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n +
      coeff (unit \ arcs 1050) n := by
  apply signed_of_joint_budget hn
    (A := (1148820 / 1000000 : ℝ) * H)
    (P := (517432000000000 : ℝ)) hmajor hpair
  norm_num [H]

/-- The same budget with the exact paper upper bound recorded as a decimal
rational. -/
theorem class_none_tight_numeric :
    ((1148820 / 1000000 : ℝ) - 1 / 4) * (H : ℝ) <
      (1737.08 : ℝ) * (517432000000000 : ℝ) := by
  norm_num [H]

#print axioms signed_of_class_none_tight
end
end MixedCircle
