import PairBudgetGeneral
namespace MixedCircle
noncomputable section

/-- Tightened pair thresholds obtained by instantiating the paper's
pointwise major-arc upper table directly. -/
theorem signed_of_class_3_tight
    {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hmajor : coeff (arcs 105) n < (2081555 / 1000000 : ℝ) * H)
    (hpair : (1054387247564879 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  apply signed_of_joint_budget hn (A := (2081555 / 1000000 : ℝ) * H)
    (P := (1054387247564879 : ℝ)) hmajor hpair
  norm_num [H]

theorem signed_of_class_5_tight
    {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hmajor : coeff (arcs 105) n < (1427133 / 1000000 : ℝ) * H)
    (hpair : (677650424850900 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  apply signed_of_joint_budget hn (A := (1427133 / 1000000 : ℝ) * H)
    (P := (677650424850900 : ℝ)) hmajor hpair
  norm_num [H]

theorem signed_of_class_35_tight
    {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hmajor : coeff (arcs 105) n < (2580590 / 1000000 : ℝ) * H)
    (hpair : (1341671080203560 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  apply signed_of_joint_budget hn (A := (2580590 / 1000000 : ℝ) * H)
    (P := (1341671080203560 : ℝ)) hmajor hpair
  norm_num [H]

theorem signed_of_class_7_tight
    {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hmajor : coeff (arcs 105) n < (1306533 / 1000000 : ℝ) * H)
    (hpair : (608223570589726 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  apply signed_of_joint_budget hn (A := (1306533 / 1000000 : ℝ) * H)
    (P := (608223570589726 : ℝ)) hmajor hpair
  norm_num [H]

theorem signed_of_class_37_tight
    {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hmajor : coeff (arcs 105) n < (2370512 / 1000000 : ℝ) * H)
    (hpair : (1220733644967417 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  apply signed_of_joint_budget hn (A := (2370512 / 1000000 : ℝ) * H)
    (P := (1220733644967417 : ℝ)) hmajor hpair
  norm_num [H]

theorem signed_of_class_57_tight
    {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hmajor : coeff (arcs 105) n < (1629466 / 1000000 : ℝ) * H)
    (hpair : (794129228360237 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  apply signed_of_joint_budget hn (A := (1629466 / 1000000 : ℝ) * H)
    (P := (794129228360237 : ℝ)) hmajor hpair
  norm_num [H]

theorem signed_of_class_357_tight
    {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hmajor : coeff (arcs 105) n < (2956791 / 1000000 : ℝ) * H)
    (hpair : (1558241992308933 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  apply signed_of_joint_budget hn (A := (2956791 / 1000000 : ℝ) * H)
    (P := (1558241992308933 : ℝ)) hmajor hpair
  norm_num [H]

#print axioms signed_of_class_357_tight
end
end MixedCircle
