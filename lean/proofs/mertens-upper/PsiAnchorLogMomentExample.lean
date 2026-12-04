import BasePrimePages
import PsiAnchorLogMoment
import PsiLogBucketTable

namespace MertensPsiFactorial

open Finset MertensFixedLog VerifiedPrimeCount
open scoped ArithmeticFunction.Moebius

private def weight : ℕ → ℤ := moebiusReplayWithPrimeFlag (primeFlagFromPages allPrimePages)

private abbrev indices : Finset ℕ := Ioc 983615 984095
private abbrev quotient (d : ℕ) : ℕ := 10 ^ 12 / d

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem checkedMoment :
    logFactorialMomentUpper cachedLogBucket (∑ d ∈ indices, weight d)
      (∑ d ∈ indices, weight d * ((quotient d : ℤ) - quotient 984095))
      (∑ d ∈ indices, (weight d).toNat) (quotient 984095) (quotient 983616) =
        440570007750752987986662 := by decide +kernel

theorem trillion_large_moment_example :
    (scale : ℝ) * (∑ d ∈ indices, (μ d : ℝ) * Real.log ((quotient d).factorial : ℝ)) ≤
      440570007750752987986662 := by
  have hBounds : ∀ d ∈ indices, quotient 984095 ≤ quotient d ∧ quotient d ≤ quotient 983616 := by
    intro d hd
    have hd' := mem_Ioc.mp hd
    exact ⟨Nat.div_le_div_left hd'.2 (by omega), Nat.div_le_div_left (by omega) (by decide)⟩
  have h := scaled_logFactorial_weighted_moment indices cachedLogBucket cachedLogBuckets_checked
    weight quotient (by decide) (by decide) hBounds
  rw [checkedMoment] at h
  have hEq : (∑ d ∈ indices, (weight d : ℝ) * Real.log ((quotient d).factorial : ℝ)) =
      ∑ d ∈ indices, (μ d : ℝ) * Real.log ((quotient d).factorial : ℝ) := by
    apply sum_congr rfl
    intro d hd
    rw [show weight d = μ d from moebiusReplayWithPrimeFlag_eq _ 1004987 d
      ((mem_Ioc.mp hd).2.trans (by decide)) (fun _ hm => (allPrimeFlag_spec hm).1)]
  rwa [hEq] at h

#print axioms trillion_large_moment_example

end MertensPsiFactorial
