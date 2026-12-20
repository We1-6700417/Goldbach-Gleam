import EnergyWindowTight
import PairBudgetGeneral

namespace MixedCircle
noncomputable section

/-!
The exact Parseval estimate for the two prime windows applies to every
measurable subset of the unit interval.  In particular it gives a uniform
pointwise major-arc upper bound.  This file records the resulting numerical
bridge separately from the much sharper model-based budgets.
-/

theorem major_arc_coeff_lt_41H {n : ℕ} :
    coeff (arcs 105) n < (40 * (H : ℝ) + 1) := by
  have h := coeff_abs_le_tight_energy (arcs 105) n
    (arcs_sub 105) (arcs_measurable 105)
  have hle : coeff (arcs 105) n ≤ 40 * (H : ℝ) :=
    (le_abs_self (coeff (arcs 105) n)).trans h
  have hone : (0 : ℝ) < 1 := by norm_num
  linarith

theorem signed_of_energy40_and_pairs {n : ℕ}
    (hn : n ∈ Finset.Icc L C)
    (hpair : (22883229327376978 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 <
      coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  apply signed_of_joint_budget hn
    (A := 40 * (H : ℝ) + 1)
    (P := (22883229327376978 : ℝ))
    (major_arc_coeff_lt_41H (n := n)) hpair
  norm_num [H]

theorem energy40_pair_threshold_check :
    ((40 * (H : ℝ) + 1) - (H : ℝ) / 4) <
      (1737.08 : ℝ) * (22883229327376978 : ℝ) := by
  norm_num [H]

#print axioms major_arc_coeff_lt_41H
#print axioms signed_of_energy40_and_pairs

end
end MixedCircle
