import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Goldbach

/-- Combine a square-root bound, a linear plus square-root bound, and a fourth-power
logarithmic bound to obtain the error budget used in the progression estimates. -/
theorem abs_le_inv_log_of_three_bounds {x error : ℝ} (hx : (10 : ℝ) ^ 12 ≤ x)
    (hsmall : x ≤ (10 : ℝ) ^ 19 → |error| ≤ 0.94 * √x)
    (hmiddle : (10 : ℝ) ^ 19 < x → Real.log x ≤ 71 →
      |error| ≤ Real.pi / (3 * 10 ^ 12) * x + 113.67 * √x)
    (hlarge : 71 < Real.log x → |error| ≤ 34.409 * x / (Real.log x) ^ 4) :
    |error| ≤ x / (10080 * Real.log x) := by
  have hx1 : 1 < x := (by norm_num : (1 : ℝ) < (10 : ℝ) ^ 12).trans_le hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx1.le
  have hlog := Real.log_pos hx1
  have hs := Real.sqrt_nonneg x
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0
  have hden : 0 < 10080 * Real.log x := mul_pos (by norm_num) hlog
  apply (le_div_iff₀ hden).2
  by_cases h19 : x ≤ (10 : ℝ) ^ 19
  · have hlog10 : Real.log 10 ≤ 4 := by
      have h := Real.log_le_log (by norm_num : 0 < (10 : ℝ))
        (by norm_num : (10 : ℝ) ≤ (2 : ℝ) ^ 4)
      rw [Real.log_pow] at h
      norm_num at h
      linarith only [h, Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
    have hlog76 : Real.log x ≤ 76 := by
      have h := Real.log_le_log (zero_lt_one.trans hx1) h19
      rw [Real.log_pow] at h
      norm_num at h
      linarith only [h, hlog10]
    have hslo : 1000000 ≤ √x := Real.le_sqrt_of_sq_le
      ((by norm_num : (1000000 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 12).trans hx)
    calc
      |error| * (10080 * Real.log x) ≤ (0.94 * √x) * (10080 * Real.log x) :=
        mul_le_mul_of_nonneg_right (hsmall h19) hden.le
      _ ≤ (0.94 * √x) * (10080 * 76) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog76 (by norm_num))
          (mul_nonneg (by norm_num) hs)
      _ ≤ √x * √x := by
        rw [show (0.94 * √x) * (10080 * 76) = √x * (0.94 * (10080 * 76)) by ring]
        exact mul_le_mul_of_nonneg_left ((by norm_num : (0.94 : ℝ) * (10080 * 76) ≤ 1000000).trans hslo) hs
      _ = x := hsq
  · by_cases h71 : Real.log x ≤ 71
    · have hslo : 1000000000 ≤ √x := Real.le_sqrt_of_sq_le
        ((by norm_num : (1000000000 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 19).trans (le_of_not_ge h19))
      have hsupper : √x ≤ x / 1000000000 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000)).2
        simpa only [hsq] using mul_le_mul_of_nonneg_left hslo hs
      have hp := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right Real.pi_lt_four.le (by norm_num : (0 : ℝ) ≤ 3 * 10 ^ 12)) hx0
      have ht := mul_le_mul_of_nonneg_left hsupper (by norm_num : 0 ≤ (113.67 : ℝ))
      have hbudget : |error| ≤ x / 1000000 := by
        apply (hmiddle (lt_of_not_ge h19) h71).trans
        linarith only [hp, ht, hx0]
      calc
        |error| * (10080 * Real.log x) ≤ (x / 1000000) * (10080 * Real.log x) :=
          mul_le_mul_of_nonneg_right hbudget hden.le
        _ ≤ (x / 1000000) * (10080 * 71) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h71 (by norm_num))
            (div_nonneg hx0 (by norm_num))
        _ ≤ x := by linarith only [hx0]
    · have hc : (34.409 : ℝ) * 10080 ≤ (Real.log x) ^ 3 :=
        (by norm_num : (34.409 : ℝ) * 10080 ≤ 71 ^ 3).trans
          (pow_le_pow_left₀ (by norm_num) (le_of_not_ge h71) 3)
      calc
        |error| * (10080 * Real.log x) ≤
            (34.409 * x / (Real.log x) ^ 4) * (10080 * Real.log x) :=
          mul_le_mul_of_nonneg_right (hlarge (lt_of_not_ge h71)) hden.le
        _ = (34.409 * 10080) * (x * Real.log x) / (Real.log x) ^ 4 := by ring
        _ ≤ (Real.log x) ^ 3 * (x * Real.log x) / (Real.log x) ^ 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (mul_nonneg hx0 hlog.le))
            (pow_nonneg hlog.le _)
        _ = x := (div_eq_iff (pow_pos hlog 4).ne').2 (by ring)

end Goldbach
