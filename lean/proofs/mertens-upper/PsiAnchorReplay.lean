import PsiAnchorMertens
import PsiScaledFactorial

namespace MertensPsiFactorial

open Finset MertensFixedLog

private def weightedUpper (w : ℤ) (q : ℕ) : ℤ :=
  if q ≤ 1 then 0
  else if 0 ≤ w then w * (logFactorial q).2
  else w * (logFactorial q).1

private theorem le_weightedUpper (w : ℤ) (q : ℕ) :
    (w : ℝ) * ((scale : ℝ) * Real.log (q.factorial : ℝ)) ≤ (weightedUpper w q : ℝ) := by
  by_cases hq : q ≤ 1
  · have h : q = 0 ∨ q = 1 := by omega
    rcases h with rfl | rfl <;> norm_num [weightedUpper]
  · have h := logFactorial_encloses (show 0 < q by omega)
    by_cases hw : 0 ≤ w
    · simp only [weightedUpper, ite_eq_right hq, ite_eq_left hw, Int.cast_mul]
      exact mul_le_mul_of_nonneg_left h.2 (by exact_mod_cast hw)
    · simp only [weightedUpper, ite_eq_right hq, ite_eq_right hw, Int.cast_mul]
      exact mul_le_mul_of_nonpos_left h.1 (by exact_mod_cast (le_of_not_ge hw))

private def anchorTerm (N : ℕ) (m : ℕ → ℤ) (q : ℕ) : ℤ :=
  weightedUpper (m (N / q) - m (N / (q + 1))) q

/-- The integer upper sum with an input table of cumulative Möbius values. -/
def anchorUpper (N : ℕ) (m : ℕ → ℤ) : ℤ :=
  (∑ q ∈ Ioc 0 N.sqrt, anchorTerm N m q) +
    ∑ d ∈ Ioc 0 (N / (N.sqrt + 1)), anchorTerm N m (N / d)

/-- A correct table on the required quotient endpoints suffices to check the anchor. -/
theorem psi_scaled_le_anchorUpper (N : ℕ) (m : ℕ → ℤ)
    (hm : ∀ d : ℕ, 0 < d → d ≤ N + 1 → m (N / d) = mertensSum (N / d)) :
    (scale : ℝ) * Chebyshev.psi (N : ℝ) ≤ (anchorUpper N m : ℝ) := by
  let qs := (Ioc 0 N).image (fun d => N / d)
  rw [psi_eq_grouped_log_factorial, mul_sum]
  have h : (∑ q ∈ qs, (scale : ℝ) *
        (((mertensSum (N / q) - mertensSum (N / (q + 1)) : ℤ) : ℝ) *
          Real.log (q.factorial : ℝ))) ≤ ∑ q ∈ qs, (anchorTerm N m q : ℝ) := by
    apply sum_le_sum
    intro q hq
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hq
    obtain ⟨hd0, hdN⟩ := mem_Ioc.1 hd
    have hq0 := Nat.div_pos hdN hd0
    have hqN : N / d ≤ N := Nat.div_le_self ..
    unfold anchorTerm
    rw [hm (N / d) hq0 (by omega), hm (N / d + 1) (by omega) (by omega)]
    rw [mul_left_comm]
    exact le_weightedUpper _ _
  rw [sum_distinct_quotients N (fun q => (anchorTerm N m q : ℝ))] at h
  simpa only [anchorUpper, Int.cast_add, Int.cast_sum] using h

theorem psi_sub_le_of_anchorUpper (N allowance : ℕ) (m : ℕ → ℤ)
    (hm : ∀ d : ℕ, 0 < d → d ≤ N + 1 → m (N / d) = mertensSum (N / d))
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
