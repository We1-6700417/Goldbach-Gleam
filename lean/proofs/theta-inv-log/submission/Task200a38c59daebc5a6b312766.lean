import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPsi
import ResearchSupport.GRH

namespace GoldbachThetaInvLog

private theorem log_gt_hundred {x : ℝ} (hx : Real.exp 100 < x) :
    100 < Real.log x := by
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hx

private theorem log_cube_le_sqrt {x : ℝ} (hx : Real.exp 100 < x) :
    (1000000000 : ℝ) * Real.log x ^ 3 ≤ √x := by
  let y := Real.log x
  have hy : 100 < y := log_gt_hundred hx
  have hx_pos : 0 < x := (Real.exp_pos _).trans hx
  have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hlarge : (750000000000 : ℝ) ≤ Real.exp (3 * y / 10) := by
    calc
      (750000000000 : ℝ) ≤ (5 / 2 : ℝ) ^ (30 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (30 : ℕ) := pow_le_pow_left₀ (by norm_num) he _
      _ = Real.exp 30 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (3 * y / 10) := Real.exp_le_exp.mpr (by linarith)
  have hsmall : y ^ 3 / 750 ≤ Real.exp (y / 5) := by
    have h := Real.pow_div_factorial_le_exp (y / 5) (show 0 ≤ y / 5 by linarith) 3
    convert h using 1
    norm_num
    ring
  have hsqrt : Real.exp (y / 2) = √x := by
    calc
      Real.exp (y / 2) = (Real.exp y) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 1
        ring
      _ = √x := by rw [Real.sqrt_eq_rpow, show Real.exp y = x from Real.exp_log hx_pos]
  calc
    (1000000000 : ℝ) * y ^ 3 = 750000000000 * (y ^ 3 / 750) := by ring
    _ ≤ Real.exp (3 * y / 10) * Real.exp (y / 5) := by
      exact mul_le_mul hlarge hsmall (by positivity) (Real.exp_pos _).le
    _ = √x := by rw [← Real.exp_add, show 3 * y / 10 + y / 5 = y / 2 by ring, hsqrt]

private theorem sqrt_mul_log_cube_le {x : ℝ} (hx : Real.exp 100 < x) :
    √x * Real.log x ^ 3 ≤ x / 1000000000 := by
  have hx_pos : 0 < x := (Real.exp_pos _).trans hx
  have h := mul_le_mul_of_nonneg_left (log_cube_le_sqrt hx) (Real.sqrt_nonneg x)
  rw [← mul_assoc, mul_comm (√x) (1000000000 : ℝ), mul_assoc,
    Real.mul_self_sqrt hx_pos.le] at h
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000)).mpr (by rwa [mul_comm])

/-- The prime-power contribution alone is less than one percent of the target budget. -/
private theorem prime_power_error {x : ℝ} (hx : Real.exp 100 < x) :
    |Chebyshev.psi x - Chebyshev.theta x| ≤ (1 / 100000000 : ℝ) * x / Real.log x := by
  have hy := log_gt_hundred hx
  have hlog : 0 < Real.log x := by linarith
  have hx_one : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx.le
  have hpow : Real.log x ^ 2 ≤ Real.log x ^ 3 := by
    calc
      Real.log x ^ 2 = Real.log x ^ 2 * 1 := by ring
      _ ≤ Real.log x ^ 2 * Real.log x := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = Real.log x ^ 3 := by ring
  apply (le_div_iff₀ hlog).mpr
  calc
    |Chebyshev.psi x - Chebyshev.theta x| * Real.log x ≤
        (2 * √x * Real.log x) * Real.log x :=
      mul_le_mul_of_nonneg_right (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx_one) hlog.le
    _ = 2 * (√x * Real.log x ^ 2) := by ring
    _ ≤ 2 * (√x * Real.log x ^ 3) := by gcongr
    _ ≤ 2 * (x / 1000000000) := by
      exact mul_le_mul_of_nonneg_left (sqrt_mul_log_cube_le hx) (by norm_num)
    _ ≤ (1 / 100000000 : ℝ) * x := by linarith [show 0 ≤ x from (Real.exp_pos _).le.trans hx.le]

/-- The Schoenfeld shape with coefficient one already leaves room for prime powers. -/
private theorem theta_of_psi_sqrt_log_sq {x : ℝ} (hx : Real.exp 100 < x)
    (hpsi : |Chebyshev.psi x - x| ≤ √x * Real.log x ^ 2) :
    |Chebyshev.theta x - x| ≤ (1 / 1000000 : ℝ) * x / Real.log x := by
  have hlog : 0 < Real.log x := by linarith [log_gt_hundred hx]
  have hx_pos : 0 < x := (Real.exp_pos _).trans hx
  have h := calc
    |Chebyshev.theta x - x| ≤ |Chebyshev.theta x - Chebyshev.psi x| + |Chebyshev.psi x - x| :=
      abs_sub_le _ _ _
    _ ≤ (1 / 100000000 : ℝ) * x / Real.log x + √x * Real.log x ^ 2 :=
      add_le_add (by rw [abs_sub_comm]; exact prime_power_error hx) hpsi
  apply h.trans
  apply (le_div_iff₀ hlog).mpr
  calc
    ((1 / 100000000 : ℝ) * x / Real.log x + √x * Real.log x ^ 2) * Real.log x =
        (1 / 100000000 : ℝ) * x + √x * Real.log x ^ 3 := by
      rw [add_mul, div_mul_cancel₀ _ hlog.ne']
      ring
    _ ≤ (1 / 100000000 : ℝ) * x + x / 1000000000 :=
      add_le_add (le_refl _) (sqrt_mul_log_cube_le hx)
    _ ≤ (1 / 1000000 : ℝ) * x := by linarith

/-- The frozen estimate follows from the zeta nonvanishing premise in Schoenfeld. -/
private theorem theta_of_zeta_right_half_plane_nonvanishing
    (hzeta : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∀ x : ℝ, Real.exp 100 < x →
      |Chebyshev.theta x - x| ≤ (1 / 1000000 : ℝ) * x / Real.log x := by
  intro x hx
  apply theta_of_psi_sqrt_log_sq hx
  have hsmall : (73.2 : ℝ) ≤ x := by
    have h := Real.add_one_le_exp (100 : ℝ)
    linarith
  have rng : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext n
    simp [Nat.succ_le_iff]
  have h := Conjectures.Goldbach.RhSchoenfeldPsi hzeta x hsmall
  rw [Chebyshev.psi, rng]
  apply h.trans
  exact div_le_self (by positivity) (by linarith [Real.pi_gt_three])

private theorem theta_of_riemann_hypothesis (hRH : RiemannHypothesis) :
    ∀ x : ℝ, Real.exp 100 < x →
      |Chebyshev.theta x - x| ≤ (1 / 1000000 : ℝ) * x / Real.log x := by
  apply theta_of_zeta_right_half_plane_nonvanishing
  intro s hs hs_one hzero
  have htrivial : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    simp [Complex.mul_re, Complex.add_re] at hs
    linarith [show 0 ≤ (n : ℝ) by positivity]
  linarith [hRH s hzero htrivial hs_one]

end GoldbachThetaInvLog

theorem Conjectures.Cuts.Task200a38c59daebc5a6b312766 :
    ∀ (x1 : ℝ), Real.exp (100 : ℝ) < x1 →
      |Chebyshev.theta x1 - x1| ≤ (1 / 1000000 : ℝ) * x1 / Real.log x1 :=
  GoldbachThetaInvLog.theta_of_riemann_hypothesis riemannHypothesis
