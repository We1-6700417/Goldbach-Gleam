import Mathlib

-- 拆题：把 θ 的显式误差界归约为 ψ 的误差界与小区间的直接验证。
-- 小区间直接用第二条前提；大区间上把 ψ − θ 拆成 ψ 在各次根处的值，
-- 再用 Mathlib 的 ψ t ≤ log 4 · t + 2√t·log t 与 log 4 ≤ 1.387、log x ≤ 23.1 估计。
theorem Cut67bb9d0a
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h2 : ∀ (x1 : ℝ), (30000 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (6 : ℕ) →
      |Chebyshev.theta x1 - x1| ≤ 3.9252 * √x1) :
    ∀ (x1 : ℝ), (30000 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) →
      |Chebyshev.theta x1 - x1| ≤ 3.9252 * √x1 := by
  intro x hxlo hxhi
  rcases le_or_gt x ((10 : ℝ) ^ (6 : ℕ)) with hx6 | hx6
  · exact h2 x hxlo hx6
  have hx6le : (10 : ℝ) ^ (6 : ℕ) ≤ x := hx6.le
  have hxp : 0 < x := (by norm_num : (0 : ℝ) < (10 : ℝ) ^ (6 : ℕ)).trans_le hx6le
  have hx1 : 1 ≤ x := by linarith
  have hroot2 : x ^ (2 : ℝ)⁻¹ = √x := by
    rw [Real.sqrt_eq_rpow, one_div]

  -- 由 a ^ n ≤ y 推出 a ≤ y ^ (n 的倒数)
  have le_root_of_pow_le {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y)
      (n : ℕ) (hn : 0 < n) (h : a ^ n ≤ y) :
      a ≤ y ^ ((n : ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos ha hy (by exact_mod_cast hn)).2
    rwa [Real.rpow_natCast]

  have one_le_root (n : ℕ) (hn : 0 < n) : 1 ≤ x ^ ((n : ℕ) : ℝ)⁻¹ :=
    le_root_of_pow_le (by norm_num) hxp.le n hn (by rw [one_pow]; exact hx1)

  -- 若 x ^ p · x ^ q = √x 且 c ≤ x ^ q，则 x ^ p ≤ k · √x（k · c = 1）
  have root_bound {p q c k : ℝ} (hpq : p + q = (1 / 2 : ℝ)) (hc : c ≤ x ^ q)
      (hk : 0 ≤ k) (hkc : k * c = 1) : x ^ p ≤ k * √x := by
    have hprod : x ^ p * x ^ q = √x := by
      rw [← Real.rpow_add hxp, hpq, Real.sqrt_eq_rpow]
    calc
      x ^ p = k * (x ^ p * c) := by rw [mul_left_comm k (x ^ p) c, hkc, mul_one]
      _ ≤ k * (x ^ p * x ^ q) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hxp.le p)) hk
      _ = k * √x := by rw [hprod]

  have h6 : (10 : ℝ) ≤ x ^ (6 : ℝ)⁻¹ :=
    le_root_of_pow_le (by norm_num) hxp.le 6 (by decide) hx6le
  have h4 : (25 : ℝ) ≤ x ^ (4 : ℝ)⁻¹ :=
    le_root_of_pow_le (by norm_num) hxp.le 4 (by decide)
      ((by norm_num : (25 : ℝ) ^ 4 ≤ (10 : ℝ) ^ 6).trans hx6le)
  have h3 : (100 : ℝ) ≤ x ^ (3 : ℝ)⁻¹ :=
    le_root_of_pow_le (by norm_num) hxp.le 3 (by decide)
      ((by norm_num : (100 : ℝ) ^ 3 ≤ (10 : ℝ) ^ 6).trans hx6le)

  have b3 : x ^ (3 : ℝ)⁻¹ ≤ (0.1 : ℝ) * √x :=
    root_bound (by norm_num) h6 (by norm_num) (by norm_num)
  have b4 : x ^ (4 : ℝ)⁻¹ ≤ (0.04 : ℝ) * √x :=
    root_bound (by norm_num) h4 (by norm_num) (by norm_num)
  have b6 : x ^ (6 : ℝ)⁻¹ ≤ (0.01 : ℝ) * √x :=
    root_bound (by norm_num) h3 (by norm_num) (by norm_num)
  have b5 : x ^ (5 : ℝ)⁻¹ ≤ (0.04 : ℝ) * √x :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans b4
  have b10 : x ^ (10 : ℝ)⁻¹ ≤ (0.01 : ℝ) * √x :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans b6

  have log_four_le : Real.log 4 ≤ (1.387 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have log_x_le : Real.log x ≤ (23.1 : ℝ) := by
    calc
      Real.log x ≤ Real.log ((10 : ℝ) ^ (10 : ℕ)) := Real.log_le_log hxp hxhi
      _ = (10 : ℝ) * Real.log 10 := Real.log_pow _ _
      _ ≤ (10 : ℝ) * (2.31 : ℝ) := by
        rw [Real.log_ten_eq]
        gcongr
        linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
      _ = (23.1 : ℝ) := by norm_num

  have hψ2 : Chebyshev.psi √x ≤
      (1.387 : ℝ) * √x + (23.1 : ℝ) * x ^ (4 : ℝ)⁻¹ := by
    have h := Chebyshev.psi_le (show 1 ≤ x ^ (2 : ℝ)⁻¹ from one_le_root 2 (by decide))
    rw [Real.log_rpow hxp, Real.sqrt_eq_rpow, ← Real.rpow_mul hxp.le] at h
    have he : x ^ ((2 : ℝ)⁻¹ * ((1 : ℝ) / 2)) = x ^ (4 : ℝ)⁻¹ := by
      congr 1
      norm_num
    rw [he, hroot2] at h
    have hm1 := mul_le_mul_of_nonneg_right log_four_le (Real.sqrt_nonneg x)
    have hm2 := mul_le_mul_of_nonneg_left log_x_le (Real.rpow_nonneg hxp.le (4 : ℝ)⁻¹)
    nlinarith

  have hψ3 : Chebyshev.psi (x ^ (3 : ℝ)⁻¹) ≤
      (1.387 : ℝ) * x ^ (3 : ℝ)⁻¹ + (15.4 : ℝ) * x ^ (6 : ℝ)⁻¹ := by
    have h := Chebyshev.psi_le (show 1 ≤ x ^ (3 : ℝ)⁻¹ from one_le_root 3 (by decide))
    rw [Real.log_rpow hxp, Real.sqrt_eq_rpow, ← Real.rpow_mul hxp.le] at h
    have he : x ^ ((3 : ℝ)⁻¹ * ((1 : ℝ) / 2)) = x ^ (6 : ℝ)⁻¹ := by
      congr 1
      norm_num
    rw [he] at h
    have hm1 := mul_le_mul_of_nonneg_right log_four_le (Real.rpow_nonneg hxp.le (3 : ℝ)⁻¹)
    have hm2 := mul_le_mul_of_nonneg_left log_x_le (Real.rpow_nonneg hxp.le (6 : ℝ)⁻¹)
    nlinarith

  have hψ5 : Chebyshev.psi (x ^ (5 : ℝ)⁻¹) ≤
      (1.387 : ℝ) * x ^ (5 : ℝ)⁻¹ + (9.24 : ℝ) * x ^ (10 : ℝ)⁻¹ := by
    have h := Chebyshev.psi_le (show 1 ≤ x ^ (5 : ℝ)⁻¹ from one_le_root 5 (by decide))
    rw [Real.log_rpow hxp, Real.sqrt_eq_rpow, ← Real.rpow_mul hxp.le] at h
    have he : x ^ ((5 : ℝ)⁻¹ * ((1 : ℝ) / 2)) = x ^ (10 : ℝ)⁻¹ := by
      congr 1
      norm_num
    rw [he] at h
    have hm1 := mul_le_mul_of_nonneg_right log_four_le (Real.rpow_nonneg hxp.le (5 : ℝ)⁻¹)
    have hm2 := mul_le_mul_of_nonneg_left log_x_le (Real.rpow_nonneg hxp.le (10 : ℝ)⁻¹)
    nlinarith

  -- 素数幂修正项的估计
  have hsplit := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  rw [hroot2] at hsplit
  have hcorr : Chebyshev.psi x - Chebyshev.theta x ≤ (2.76 : ℝ) * √x := by
    have hs0 := Real.sqrt_nonneg x
    linarith

  have hψ := abs_le.mp (h1 x hx6le hxhi)
  have hθψ := Chebyshev.theta_le_psi x
  rw [abs_le]
  constructor <;> linarith

open Lean in
run_cmd do
  let env ← Lean.getEnv
  let mut names := #[]
  for (n, _) in env.constants.toList do
    if (env.getModuleIdxFor? n).isNone then
      names := names.push n
  Lean.logInfo m!"constants without an importing module (declared in this session): {names.toList}"
