import PsiAnchorMertens
import PsiScaledFactorial
import PsiMobiusReplay

namespace MertensPsiFactorial

open Finset MertensFixedLog
open scoped ArithmeticFunction.Moebius

private def weightedUpperWith (encloseFactorial : ℕ → ℤ × ℤ) (w : ℤ) (q : ℕ) : ℤ :=
  if q ≤ 1 ∨ w = 0 then 0
  else if 0 ≤ w then w * (encloseFactorial q).2
  else w * (encloseFactorial q).1

private theorem le_weightedUpperWith (encloseFactorial : ℕ → ℤ × ℤ)
    (hBounds : ∀ q > 0, ((encloseFactorial q).1 : ℝ) ≤ (scale : ℝ) * Real.log (q.factorial : ℝ) ∧
      (scale : ℝ) * Real.log (q.factorial : ℝ) ≤ ((encloseFactorial q).2 : ℝ))
    (w : ℤ) (q : ℕ) :
    (w : ℝ) * ((scale : ℝ) * Real.log (q.factorial : ℝ)) ≤ (weightedUpperWith encloseFactorial w q : ℝ) := by
  by_cases hq : q ≤ 1
  · have h : q = 0 ∨ q = 1 := by omega
    rcases h with rfl | rfl <;> norm_num [weightedUpperWith]
  · by_cases hw0 : w = 0
    · subst w
      simp [weightedUpperWith]
    · have h := hBounds q (by omega)
      have hSkip : ¬(q ≤ 1 ∨ w = 0) := fun h => h.elim hq hw0
      by_cases hw : 0 ≤ w
      · simp only [weightedUpperWith, ite_eq_right hSkip, ite_eq_left hw, Int.cast_mul]
        exact mul_le_mul_of_nonneg_left h.2 (by exact_mod_cast hw)
      · simp only [weightedUpperWith, ite_eq_right hSkip, ite_eq_right hw, Int.cast_mul]
        exact mul_le_mul_of_nonpos_left h.1 (by exact_mod_cast (le_of_not_ge hw))

private abbrev weightedUpper := weightedUpperWith logFactorial

private theorem le_weightedUpper (w : ℤ) (q : ℕ) :
    (w : ℝ) * ((scale : ℝ) * Real.log (q.factorial : ℝ)) ≤ (weightedUpper w q : ℝ) :=
  le_weightedUpperWith logFactorial (fun _ => logFactorial_encloses) w q

private def anchorTerm (N : ℕ) (m : ℕ → ℤ) (q : ℕ) : ℤ :=
  weightedUpper (m (N / q) - m (N / (q + 1))) q

/-- For large quotients each divisor index contributes one Möbius value. -/
def anchorUpperLargeBlock (N lo hi : ℕ) : ℤ :=
  ∑ d ∈ Ioc lo hi, weightedUpper (μ d) (N / d)

theorem anchorUpperLargeBlock_join (N : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    anchorUpperLargeBlock N a b + anchorUpperLargeBlock N b c = anchorUpperLargeBlock N a c :=
  sum_Ioc_consecutive (fun d => weightedUpper (μ d) (N / d)) hab hbc

theorem largeBlock_scaled_le (N lo hi : ℕ) :
    (scale : ℝ) * (∑ d ∈ Ioc lo hi, (μ d : ℝ) * Real.log ((N / d).factorial : ℝ)) ≤
      (anchorUpperLargeBlock N lo hi : ℝ) := by
  rw [anchorUpperLargeBlock, Int.cast_sum, mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [mul_left_comm]
  exact le_weightedUpper _ _

def anchorUpperLargeBlockWithWeights (table : ℕ → Interval) (weight : ℕ → ℤ) (N lo hi : ℕ) : ℤ :=
  ∑ d ∈ Ioc lo hi, weightedUpperWith (logFactorialBucketed table) (weight d) (N / d)

theorem anchorUpperLargeBlockWithWeights_join (table : ℕ → Interval) (weight : ℕ → ℤ)
    (N : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    anchorUpperLargeBlockWithWeights table weight N a b +
      anchorUpperLargeBlockWithWeights table weight N b c =
        anchorUpperLargeBlockWithWeights table weight N a c :=
  sum_Ioc_consecutive (fun d => weightedUpperWith (logFactorialBucketed table) (weight d) (N / d)) hab hbc

def anchorUpperLargeBlockBucketed (table : ℕ → Interval) (N lo hi : ℕ) : ℤ :=
  anchorUpperLargeBlockWithWeights table moebiusReplay N lo hi

theorem anchorUpperLargeBlockBucketed_join (table : ℕ → Interval) (N : ℕ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    anchorUpperLargeBlockBucketed table N a b + anchorUpperLargeBlockBucketed table N b c =
      anchorUpperLargeBlockBucketed table N a c :=
  anchorUpperLargeBlockWithWeights_join table moebiusReplay N hab hbc

theorem largeBlock_scaled_le_withWeights (table : ℕ → Interval) (hCheck : checkLogBuckets table = true)
    (weight : ℕ → ℤ) (N lo hi : ℕ) (hWeight : ∀ d ∈ Ioc lo hi, weight d = μ d) :
    (scale : ℝ) * (∑ d ∈ Ioc lo hi, (μ d : ℝ) * Real.log ((N / d).factorial : ℝ)) ≤
      (anchorUpperLargeBlockWithWeights table weight N lo hi : ℝ) := by
  rw [anchorUpperLargeBlockWithWeights, Int.cast_sum, mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [mul_left_comm, hWeight d hd]
  exact le_weightedUpperWith (logFactorialBucketed table)
    (fun _ => logFactorialBucketed_encloses table hCheck) _ _

theorem largeBlock_scaled_le_bucketed (table : ℕ → Interval) (hCheck : checkLogBuckets table = true)
    (N lo hi : ℕ) :
    (scale : ℝ) * (∑ d ∈ Ioc lo hi, (μ d : ℝ) * Real.log ((N / d).factorial : ℝ)) ≤
      (anchorUpperLargeBlockBucketed table N lo hi : ℝ) :=
  largeBlock_scaled_le_withWeights table hCheck moebiusReplay N lo hi (fun d _ => moebiusReplay_eq d)

private theorem large_anchorWeight {N d : ℕ} (hd : 0 < d) (hk : d ≤ N / (N.sqrt + 1)) :
    mertensSum (N / (N / d)) - mertensSum (N / (N / d + 1)) = μ d := by
  obtain ⟨hHi, hLo⟩ := large_quotient_endpoints hd hk
  have hStep := mertensSum_succ (d - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hStep
  rw [hHi, hLo]
  omega

/-- The integer upper sum with an input table of cumulative Möbius values. -/
def anchorUpper (N : ℕ) (m : ℕ → ℤ) : ℤ :=
  (∑ q ∈ Ioc 0 N.sqrt, anchorTerm N m q) +
    anchorUpperLargeBlock N 0 (N / (N.sqrt + 1))

/-- A correct table on the required quotient endpoints suffices to check the anchor. -/
theorem psi_scaled_le_anchorUpper (N : ℕ) (m : ℕ → ℤ)
    (hm : ∀ d : ℕ, 0 < d → d ≤ N.sqrt + 1 → m (N / d) = mertensSum (N / d)) :
    (scale : ℝ) * Chebyshev.psi (N : ℝ) ≤ (anchorUpper N m : ℝ) := by
  rw [psi_eq_grouped_log_factorial, mul_sum, sum_distinct_quotients N]
  simp only [anchorUpper, anchorUpperLargeBlock, Int.cast_add, Int.cast_sum]
  apply add_le_add
  · refine sum_le_sum fun q hq => ?_
    obtain ⟨hq0, hqs⟩ := mem_Ioc.1 hq
    unfold anchorTerm
    rw [hm q hq0 (by omega), hm (q + 1) (by omega) (by omega)]
    rw [mul_left_comm]
    exact le_weightedUpper _ _
  · refine sum_le_sum fun d hd => ?_
    obtain ⟨hd0, hdk⟩ := mem_Ioc.1 hd
    rw [large_anchorWeight hd0 hdk, mul_left_comm]
    exact le_weightedUpper _ _

theorem psi_sub_le_of_anchorUpper (N allowance : ℕ) (m : ℕ → ℤ)
    (hm : ∀ d : ℕ, 0 < d → d ≤ N.sqrt + 1 → m (N / d) = mertensSum (N / d))
    (h : anchorUpper N m ≤ (scale * (N + allowance) : ℕ)) :
    Chebyshev.psi (N : ℝ) - (N : ℝ) ≤ (allowance : ℝ) := by
  have hScale : (0 : ℝ) < scale := by norm_num [scale]
  have h' : (anchorUpper N m : ℝ) ≤ (scale : ℝ) * ((N : ℝ) + allowance) := by exact_mod_cast h
  exact sub_le_iff_le_add.mpr (by
    simpa only [add_comm] using le_of_mul_le_mul_left ((psi_scaled_le_anchorUpper N m hm).trans h') hScale)

theorem psi_sub_le_of_checkedTables (N cutoff allowance : ℕ) (table : ℕ → ℤ)
    (hBase : checkMertensBase cutoff table = true)
    (hRec : checkLargeQuotients N cutoff table = true)
    (hSum : anchorUpper N table ≤ (scale * (N + allowance) : ℕ)) :
    Chebyshev.psi (N : ℝ) - (N : ℝ) ≤ (allowance : ℝ) := by
  have hTable := table_correct_of_checkLarge N cutoff table (base_correct_of_check cutoff table hBase) hRec
  exact psi_sub_le_of_anchorUpper N allowance table (fun d hd _ => hTable d hd) hSum

end MertensPsiFactorial
