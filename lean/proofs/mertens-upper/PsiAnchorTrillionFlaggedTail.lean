import BasePrimePages
import PsiAnchorReplay
import PsiLogBucketTable

namespace MertensPsiFactorial

open Finset MertensFixedLog VerifiedPrimeCount
open scoped ArithmeticFunction.Moebius

private def tailWeight : ℕ → ℤ := moebiusReplayWithPrimeFlag (primeFlagFromPages allPrimePages)

set_option maxRecDepth 500000 in
set_option maxHeartbeats 0 in
theorem trillion_flagged_tail_checked :
    anchorUpperLargeBlockWithWeights cachedLogBucket tailWeight (10 ^ 12) 983615 999999 =
      899675647869713489901297 := by decide +kernel

theorem trillion_flagged_tail_bound :
    (scale : ℝ) *
      (∑ d ∈ Ioc 983615 999999, (μ d : ℝ) * Real.log (((10 ^ 12 : ℕ) / d).factorial : ℝ)) ≤
      899675647869713489901297 := by
  have hWeight : ∀ d ∈ Ioc 983615 999999, tailWeight d = μ d := by
    intro d hd
    have hSmall : d ≤ 1004987 := (mem_Ioc.mp hd).2.trans (by decide)
    exact moebiusReplayWithPrimeFlag_eq _ 1004987 d hSmall
      (fun _ hm => (allPrimeFlag_spec hm).1)
  have h := largeBlock_scaled_le_withWeights cachedLogBucket cachedLogBuckets_checked tailWeight
    (10 ^ 12) 983615 999999 hWeight
  rw [trillion_flagged_tail_checked] at h
  exact h

#print axioms trillion_flagged_tail_bound

end MertensPsiFactorial
