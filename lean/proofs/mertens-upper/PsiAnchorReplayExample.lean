import PsiAnchorSmallParts
import PsiLogBucketTable

namespace MertensPsiFactorial

private def base : Array ℤ := #[
  0, 1, 0, -1, -1, -2, -1, -2, -2, -2, -1, -2, -2, -3, -2,
  -1, -1, -2, -2, -3, -3, -2, -1, -2, -2, -2, -1, -1, -1, -2,
  -3, -4, -4, -3, -2, -1, -1, -2, -1, 0, 0, -1, -2, -3, -3,
  -3, -2, -3, -3, -3, -3, -2, -2, -3, -3, -2, -2, -1, 0, -1,
  -1, -2, -1, -1, -1, 0, -1, -2, -2, -1, -2, -3, -3, -4, -3,
  -3, -3, -2, -3, -4, -4, -4, -3, -4, -4, -3, -2, -1, -1, -2,
  -2, -1, -1, 0, 1, 2, 2, 1, 1, 1, 1]
private def large : Array ℤ := #[
  -23, 2, 17, -1, 5, -11, 9, -3, -13, 2, -1, -3, -3, -3, -12,
  -3, 6, 5, -2, -6, -6, -4, -5, 1, 1, -2, -2, -1, 3, 0,
  -4, -3, -2, -8, -7, -4, -2, -2, -1, -1, -2, 0, 0, 3, 4,
  2, -2, -3, -5, -8, -6, -5, -3, -3, -4, -2, -4, -2, -1, 0,
  0, 1, -1, -1, -1, -1, 0, 1, -1, -2, -4, -3, -1, -1, -2,
  -3, -1, -2, -1, -1, -1, -3, -3, -3, -5, -5, -6, -5, -4, -4,
  -4, -3, -3, -2, -3, -2, -2, -1, 0]

private def table (n : ℕ) : ℤ :=
  if n ≤ 100 then base[n]?.getD 0 else large[10000 / n - 1]?.getD 0

set_option maxRecDepth 20000 in
private theorem checkedBase : checkMertensBase 100 table = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem checkedRecurrence : checkLargeQuotients 10000 100 table = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem checkedAnchor : anchorUpper 10000 table =
    (MertensFixedLog.scale : ℤ) * 10000 + 16642192762691391 := by decide +kernel

theorem psi10000_error_le : Chebyshev.psi (10000 : ℝ) - 10000 ≤ 15 := by
  apply psi_sub_le_of_checkedTables 10000 100 15 table checkedBase checkedRecurrence
  rw [checkedAnchor]
  norm_num [MertensFixedLog.scale]

#print axioms psi10000_error_le

open MertensFixedLog

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem checkedSmall : anchorUpperSmallParts cachedLogBucket table 10000 =
    -1261741659415910786 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem checkedLarge : anchorUpperLargeBlockBucketed cachedLogBucket 10000 0 99 =
    12535837671843030341 := by decide +kernel

set_option maxRecDepth 20000 in
theorem psi10000_error_le_by_parts : Chebyshev.psi (10000 : ℝ) - 10000 ≤ 14 := by
  have hTable := table_correct_of_checkLarge 10000 100 table
    (base_correct_of_check 100 table checkedBase) checkedRecurrence
  have hLarge := largeBlock_scaled_le_bucketed cachedLogBucket cachedLogBuckets_checked 10000 0 99
  rw [checkedLarge] at hLarge
  have hQuot : (10000 : ℕ) / (Nat.sqrt 10000 + 1) = 99 := by
    rw [show Nat.sqrt 10000 = 100 from Nat.sqrt_eq 100]
  refine psi_sub_le_of_replay_parts cachedLogBucket cachedLogBuckets_checked table
    (N := 10000) (allowance := 14) (large := 12535837671843030341) (by decide) ?_ ?_ ?_
  · intro d hd _
    exact hTable d (by omega)
  · rw [hQuot]
    exact hLarge
  · rw [checkedSmall]
    decide

#print axioms psi10000_error_le_by_parts

end MertensPsiFactorial
