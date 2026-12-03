import PsiAnchorReplay

namespace MertensPsiFactorial

open Finset
open scoped ArithmeticFunction.Moebius

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem trillion_large_wide_block_checked : anchorUpperLargeBlock (10 ^ 12) 0 16384 =
    1090819189513568684070325464 := by decide +kernel

theorem trillion_large_wide_block_bound :
    (MertensFixedLog.scale : ℝ) *
      (∑ d ∈ Ioc 0 16384, (μ d : ℝ) * Real.log (((10 ^ 12 : ℕ) / d).factorial : ℝ)) ≤
      1090819189513568684070325464 := by
  have h := largeBlock_scaled_le (10 ^ 12) 0 16384
  rw [trillion_large_wide_block_checked] at h
  exact h

#print axioms trillion_large_wide_block_bound

end MertensPsiFactorial
