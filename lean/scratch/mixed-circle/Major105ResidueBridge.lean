import PairBudgetGeneral

namespace MixedCircle
noncomputable section

/-!
The finite-height major-arc calculation is naturally split according to the
small prime divisors of `n`.  This file records the exact pointwise budgets
which would close the target once a genuine prime-pair lower bound is supplied
in the corresponding class.  The hypotheses deliberately keep the analytic
major-arc estimate and the arithmetic pair estimate separate.

The upper coefficients are rounded upward from the finite-height table in
`docs/findings/major105.md`.  Each pair threshold is the least integer which
pays `(upper - 1/4) H` at the certified weight `1737.08`.
-/

theorem signed_of_class_none
    {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hmajor : coeff (arcs 105) n < (1149 / 1000 : ℝ) * H)
    (hpair : (517535173970111 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  apply signed_of_joint_budget hn (A := (1149 / 1000 : ℝ) * H)
    (P := (517535173970111 : ℝ)) hmajor hpair
  norm_num [H]

theorem signed_of_class_3
    {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hmajor : coeff (arcs 105) n < (2082 / 1000 : ℝ) * H)
    (hpair : (1054643424597601 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  apply signed_of_joint_budget hn (A := (2082 / 1000 : ℝ) * H)
    (P := (1054643424597601 : ℝ)) hmajor hpair
  norm_num [H]

theorem signed_of_class_5
    {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hmajor : coeff (arcs 105) n < (1428 / 1000 : ℝ) * H)
    (hpair : (678149538305663 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  apply signed_of_joint_budget hn (A := (1428 / 1000 : ℝ) * H)
    (P := (678149538305663 : ℝ)) hmajor hpair
  norm_num [H]

theorem signed_of_class_35
    {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hmajor : coeff (arcs 105) n < (2581 / 1000 : ℝ) * H)
    (hpair : (1341907108480899 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  apply signed_of_joint_budget hn (A := (2581 / 1000 : ℝ) * H)
    (P := (1341907108480899 : ℝ)) hmajor hpair
  norm_num [H]

theorem signed_of_class_7
    {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hmajor : coeff (arcs 105) n < (1307 / 1000 : ℝ) * H)
    (hpair : (608492412554402 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  apply signed_of_joint_budget hn (A := (1307 / 1000 : ℝ) * H)
    (P := (608492412554402 : ℝ)) hmajor hpair
  norm_num [H]

theorem signed_of_class_37
    {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hmajor : coeff (arcs 105) n < (2371 / 1000 : ℝ) * H)
    (hpair : (1221014576185323 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  apply signed_of_joint_budget hn (A := (2371 / 1000 : ℝ) * H)
    (P := (1221014576185323 : ℝ)) hmajor hpair
  norm_num [H]

theorem signed_of_class_57
    {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hmajor : coeff (arcs 105) n < (1630 / 1000 : ℝ) * H)
    (hpair : (794436640799503 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  apply signed_of_joint_budget hn (A := (1630 / 1000 : ℝ) * H)
    (P := (794436640799503 : ℝ)) hmajor hpair
  norm_num [H]

theorem signed_of_class_357
    {n : ℕ} (hn : n ∈ Finset.Icc L C)
    (hmajor : coeff (arcs 105) n < (2957 / 1000 : ℝ) * H)
    (hpair : (1558362309162503 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  apply signed_of_joint_budget hn (A := (2957 / 1000 : ℝ) * H)
    (P := (1558362309162503 : ℝ)) hmajor hpair
  norm_num [H]

#print axioms signed_of_class_none

end
end MixedCircle
