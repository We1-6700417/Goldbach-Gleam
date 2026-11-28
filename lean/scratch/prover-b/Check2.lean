import Mathlib

#check @Real.log_five_lt_d9
#check @Real.log_five_gt_d9
#check @Real.log_rpow
#check @Real.rpow_mul
#check @Real.rpow_le_rpow_of_exponent_le
#check @Real.log_le_log
#check @Chebyshev.psi_le
#check @Chebyshev.theta_le_psi
#check @Real.log_le_log_iff
#check @Real.log_le_iff_le_exp

-- ring / norm_num behaviour on inverse-numeral exponents
example (x L B : ℝ) : 2 * B * ((2 : ℝ)⁻¹ * L) = B * L := by ring
example (x L B : ℝ) : 2 * B * ((3 : ℝ)⁻¹ * L) = (2 / 3 : ℝ) * (B * L) := by ring
example (x L B : ℝ) : 2 * B * ((5 : ℝ)⁻¹ * L) = ((2 : ℝ) / 5) * (B * L) := by ring
example (x : ℝ) : x ^ ((3 : ℝ)⁻¹ * ((1 : ℝ) / 2)) = x ^ ((6 : ℕ) : ℝ)⁻¹ := by congr 1; norm_num
example (x : ℝ) : x ^ ((3 : ℝ)⁻¹ * (2 : ℝ)⁻¹) = x ^ ((6 : ℕ) : ℝ)⁻¹ := by congr 1; norm_num
example (x : ℝ) : x ^ ((5 : ℝ)⁻¹ * ((1 : ℝ) / 2)) = x ^ ((10 : ℕ) : ℝ)⁻¹ := by congr 1; norm_num
example : ((5 : ℕ) : ℝ)⁻¹ + ((5 : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) := by norm_num
example : ((2 : ℕ) : ℝ)⁻¹ + ((4 : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) := by norm_num
example : ((10 : ℝ) ^ ((6 : ℕ) : ℝ)) = (10 : ℝ) ^ (6 : ℕ) := by rw [Real.rpow_natCast]
example : (50 : ℝ) ^ 10 ≤ (10 : ℝ) ^ 18 := by norm_num
example : (250 : ℝ) ^ 5 ≤ (10 : ℝ) ^ 12 := by norm_num
example (x L B A : ℝ) (h1 : Real.log 4 ≤ 1.387) (h2 : L ≤ 23.1) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Real.log 4 * A + 2 * B * ((2 : ℝ)⁻¹ * L) ≤ 1.387 * A + 23.1 * B := by
  have h3 := mul_le_mul_of_nonneg_right h1 hA
  have h4 := mul_le_mul_of_nonneg_left h2 hB
  nlinarith
