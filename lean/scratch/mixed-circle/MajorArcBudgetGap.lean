import Mathlib
namespace MixedCircle
 theorem bmor_budget_le_half_budget {m : ℕ} (hm : 0 < m)
    (hlog : (5 / 21 : ℝ) < Real.log (m : ℝ)) :
    (m : ℝ) / (840 * Real.log (m : ℝ)) < (m : ℝ) / 200 := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlogpos : (0 : ℝ) < Real.log (m : ℝ) := by linarith
  have hden : (0 : ℝ) < 840 * Real.log (m : ℝ) := by positivity
  apply (div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 200)).mpr
  nlinarith
 theorem half_budget_does_not_imply_bmor {m : ℕ} (hm : 0 < m)
    (hlog : (5 / 21 : ℝ) < Real.log (m : ℝ)) :
    ¬ ((m : ℝ) / 200 ≤ (m : ℝ) / (840 * Real.log (m : ℝ))) := by
  have h := bmor_budget_le_half_budget hm hlog
  exact not_le_of_gt h
 theorem ten16_log_gap :
    (5 / 21 : ℝ) < Real.log ((10^16 : ℕ) : ℝ) := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < (10^16 : ℝ))
  norm_num at h ⊢
  linarith
end MixedCircle
