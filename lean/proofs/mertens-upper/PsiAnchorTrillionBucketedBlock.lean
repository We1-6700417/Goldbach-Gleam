import PsiAnchorReplay
import PsiLogBucketTable

namespace MertensPsiFactorial

open Finset MertensFixedLog
open scoped ArithmeticFunction.Moebius

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem trillion_bucketed_checked : anchorUpperLargeBlockBucketed cachedLogBucket (10 ^ 12) 0 16384 =
    1090819189513582882434557740 := by decide +kernel

theorem trillion_bucketed_bound :
    (scale : ℝ) *
      (∑ d ∈ Ioc 0 16384, (μ d : ℝ) * Real.log (((10 ^ 12 : ℕ) / d).factorial : ℝ)) ≤
      1090819189513582882434557740 := by
  have h := largeBlock_scaled_le_bucketed cachedLogBucket cachedLogBuckets_checked (10 ^ 12) 0 16384
  rw [trillion_bucketed_checked] at h
  exact h

#print axioms trillion_bucketed_bound

end MertensPsiFactorial
