import MertensAdaptiveGrid
import PsiLeftPrimePowers
import PsiLeftWitnessFirstGrid

namespace MertensPsiLeftGrid

theorem first_cell_of_anchor
    (hAnchor : Chebyshev.psi (1000000000000 : ℝ) - 1000000000000 ≤ 1500000)
    {x : ℝ} (hlo : 1000000000000 ≤ x) (hhi : x ≤ 1000004000000) :
    Chebyshev.psi x - x ≤ 6836e-9 * x - 1.12 * Real.sqrt x := by
  have hCount : (primeCount (gridPoint 0) (gridPoint 1) : ℝ) ≤ 144529 := by
    exact_mod_cast psiLeftPrimeCardUpper_1000000000000_1000004000000
  have hTheta := theta_sub_le_primeCount_mul_log
    (a := gridPoint 0) (b := gridPoint 1) (by decide)
  have hLog := log_gridPoint_le 1
  have hLogNonneg : 0 ≤ Real.log (gridPoint 1 : ℝ) := Real.log_nonneg (by norm_num [gridPoint])
  have hWeight := mul_le_mul hCount hLog hLogNonneg (by norm_num : (0 : ℝ) ≤ 144529)
  have hPowers := grid_prime_power_correction_le 1 (by decide)
  refine MertensAdaptiveGrid.of_endpoint (by norm_num) hlo hhi ?_
  unfold MertensAdaptiveGrid.allowance
  rw [show Real.sqrt (1000000000000 : ℝ) = 1000000 by
    rw [show (1000000000000 : ℝ) = (1000000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hZero : (gridPoint 0 : ℝ) = 1000000000000 := by norm_num [gridPoint]
  have hOne : (gridPoint 1 : ℝ) = 1000004000000 := by norm_num [gridPoint]
  simp only [hZero, hOne] at hTheta hWeight hPowers
  nlinarith only [hTheta, hWeight, hPowers, hAnchor]

#print axioms first_cell_of_anchor

end MertensPsiLeftGrid
