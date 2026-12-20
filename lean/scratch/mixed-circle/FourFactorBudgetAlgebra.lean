import Mathlib

namespace MixedCircle.Wheel.FourWindow

/-- Algebraic form of the two-sided four-factor parity budget.
The variables are the candidate count, prime-pair count, Liouville sums,
three-factor counts, and the two cross terms in the exact identity. -/
theorem two_sided_budget_algebra
    {N P LP LQ LPQ TP TQ xp xq xpq tp tq yq yp z : ℝ}
    (hid : 4 * P = N - xp - xq + xpq - 2 * tp + 2 * yq - 2 * tq + 2 * yp + 4 * z)
    (hN : LP + LQ + LPQ + 4 * TP + 4 * TQ + 4 * P ≤ N)
    (hxp : xp ≤ LP)
    (hxq : xq ≤ LQ)
    (hxpq : -LPQ ≤ xpq)
    (htp : tp ≤ TP)
    (htq : tq ≤ TQ)
    (hyq : -TQ ≤ yq)
    (hyp : -TP ≤ yp)
    (hz : 0 ≤ z) :
    (N - LP - LQ - LPQ - 4 * TP - 4 * TQ) / 4 ≤ P := by
  linarith

/-- The exact numeric budget that would close the 3-divisible branch after
combining the two-sided parity identity with the 0.73H major-arc budget. -/
theorem three_divisible_budget_numeric :
    ((2500000000000000 : ℝ) - 200000000000000 - 200000000000000 -
      200000000000000 - 4 * 10000000000000 - 4 * 10000000000000) / 4
      ≥ 277000000000000 := by
  norm_num

/-- The same symmetric Liouville budget is insufficient for the generic
four-factor count, even before any analytic estimate is added. -/
theorem generic_four_factor_budget_numeric :
    ((1221000000000000 : ℝ) - 200000000000000 - 200000000000000 -
      200000000000000 - 4 * 10000000000000 - 4 * 10000000000000) / 4
      < 277000000000000 := by
  norm_num

end MixedCircle.Wheel.FourWindow

#print axioms MixedCircle.Wheel.FourWindow.two_sided_budget_algebra
#print axioms MixedCircle.Wheel.FourWindow.three_divisible_budget_numeric
#print axioms MixedCircle.Wheel.FourWindow.generic_four_factor_budget_numeric
