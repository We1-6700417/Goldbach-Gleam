import BasePrimePages
import PsiAnchorLogMoment
import PsiLogBucketTable

namespace MertensPsiFactorial

open Finset MertensFixedLog VerifiedPrimeCount
open scoped ArithmeticFunction.Moebius

private def tailWeight : ℕ → ℤ := moebiusReplayWithPrimeFlag (primeFlagFromPages allPrimePages)

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
private theorem tailMomentChecked :
    momentLargeReplay cachedLogBucket tailWeight (10 ^ 12) 1024 999999 17 983615 =
      899681013741300358635421 := by decide +kernel

theorem trillion_large_moment_tail :
    (scale : ℝ) * (∑ d ∈ Ioc 983615 999999, (μ d : ℝ) * Real.log (((10 ^ 12 : ℕ) / d).factorial : ℝ)) ≤
      899681013741300358635421 := by
  have h := momentLargeReplay_scaled_le cachedLogBucket cachedLogBuckets_checked
    tailWeight (10 ^ 12) 1024 (hi := 999999) (by decide) 17 983615 ?_
  · rw [tailMomentChecked] at h
    exact h
  · intro d hd
    exact moebiusReplayWithPrimeFlag_eq _ 1004987 d
      ((mem_Ioc.mp hd).2.trans (by decide)) (fun _ hm => (allPrimeFlag_spec hm).1)

#print axioms trillion_large_moment_tail

end MertensPsiFactorial
