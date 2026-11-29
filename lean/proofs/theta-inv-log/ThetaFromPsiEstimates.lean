import Conjectures.Goldbach.ExplicitPsiSubTheta
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace ChFormalization

private theorem root_bound {x : ℝ} (hx : 0 < x) (hlog : 100 < Real.log x) :
    (100000000000000 : ℝ) ≤ x ^ (1 / (3 : ℝ)) := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 :=
    (by norm_num : (2.7 : ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  calc
    (100000000000000 : ℝ) ≤ (2.7 : ℝ) ^ (33 : ℕ) := by norm_num
    _ ≤ (Real.exp 1) ^ (33 : ℕ) := pow_le_pow_left₀ (by norm_num) he 33
    _ = Real.exp 33 := by rw [Real.exp_one_pow]; norm_num
    _ ≤ x ^ (1 / (3 : ℝ)) := by
      rw [Real.rpow_def_of_pos hx]
      exact Real.exp_le_exp.mpr (by linarith)

private theorem sqrt_log_and_correction_bounds {x : ℝ} (hx : 0 < x)
    (hlog : 100 < Real.log x) :
    √x * Real.log x ≤ (1 / 10000000000000 : ℝ) * x ∧
      Real.log 4 * √x + 2 * x ^ (1 / 3 : ℝ) * Real.log x ≤ 15 * √x := by
  have hfactor : x ^ (1 / (3 : ℝ)) * x ^ (1 / (6 : ℝ)) = √x := by
    rw [← Real.rpow_add hx, Real.sqrt_eq_rpow]
    norm_num
  have hlog_root : Real.log x ≤ 6 * x ^ (1 / (6 : ℝ)) := by
    have h := Real.log_le_rpow_div hx.le (by norm_num : (0 : ℝ) < 1 / 6)
    linarith only [h]
  have hsqrt : 0 ≤ √x := Real.sqrt_nonneg x
  constructor
  · have hprod : (100000000000000 : ℝ) * x ^ (1 / (6 : ℝ)) ≤ √x := by
      rw [← hfactor]
      exact mul_le_mul_of_nonneg_right (root_bound hx hlog) (by positivity)
    calc
      √x * Real.log x ≤ √x * (6 * x ^ (1 / (6 : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog_root hsqrt
      _ ≤ √x * ((1 / 10000000000000 : ℝ) * √x) := by
        exact mul_le_mul_of_nonneg_left
          (by linarith only [hprod, Real.rpow_nonneg hx.le (1 / 6)]) hsqrt
      _ = (1 / 10000000000000 : ℝ) * (√x * √x) := by ring
      _ = (1 / 10000000000000 : ℝ) * x := by rw [Real.mul_self_sqrt hx.le]
  · have hlog4 : Real.log 4 ≤ 3 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      norm_num at h ⊢
      exact h
    calc
      Real.log 4 * √x + 2 * x ^ (1 / 3 : ℝ) * Real.log x ≤
          3 * √x + 2 * x ^ (1 / 3 : ℝ) * (6 * x ^ (1 / (6 : ℝ))) :=
        add_le_add (mul_le_mul_of_nonneg_right hlog4 hsqrt)
          (mul_le_mul_of_nonneg_left hlog_root (by positivity))
      _ = 3 * √x + 12 * (x ^ (1 / 3 : ℝ) * x ^ (1 / (6 : ℝ))) := by ring
      _ = 15 * √x := by rw [hfactor]; ring

private theorem two_le_of_exp_lt {x : ℝ} (hx : Real.exp 100 < x) : 2 ≤ x := by
  linarith only [Real.add_one_le_exp 100, hx]

private theorem log_gt_hundred {x : ℝ} (hx : Real.exp 100 < x) : 100 < Real.log x := by
  simpa using Real.log_lt_log (Real.exp_pos 100) hx

/-- Above `exp 100`, the prime power contribution uses at most one thousandth of the
target error budget. -/
theorem prime_power_correction {x : ℝ} (hx : Real.exp 100 < x) :
    0 ≤ Chebyshev.psi x - Chebyshev.theta x ∧
      Chebyshev.psi x - Chebyshev.theta x ≤ (1 / 1000000000 : ℝ) * x / Real.log x := by
  have hxpos := (Real.exp_pos 100).trans hx
  have hlog := log_gt_hundred hx
  have hlogpos : 0 < Real.log x := (by norm_num : (0 : ℝ) < 100).trans hlog
  have hbounds := sqrt_log_and_correction_bounds hxpos hlog
  have hcorr := Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound (two_le_of_exp_lt hx)
  refine ⟨hcorr.1, (le_div_iff₀ hlogpos).2 ?_⟩
  calc
    (Chebyshev.psi x - Chebyshev.theta x) * Real.log x ≤ (15 * √x) * Real.log x :=
      mul_le_mul_of_nonneg_right (hcorr.2.trans hbounds.2) hlogpos.le
    _ ≤ (1 / 1000000000 : ℝ) * x := by
      linarith only [hbounds.1, hxpos.le]

/-- Transfer a pointwise psi estimate with room for prime powers to the target theta bound. -/
theorem theta_bound_of_psi_budget {x : ℝ} (hx : Real.exp 100 < x)
    (hpsi : |Chebyshev.psi x - x| ≤ (999 / 1000000000 : ℝ) * x / Real.log x) :
    |Chebyshev.theta x - x| ≤ (1 / 1000000 : ℝ) * x / Real.log x := by
  have hcorr := prime_power_correction hx
  calc
    |Chebyshev.theta x - x| = |(Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x)| := by
      congr 1
      ring
    _ ≤ |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := abs_sub _ _
    _ ≤ (999 / 1000000000 : ℝ) * x / Real.log x + (1 / 1000000000 : ℝ) * x / Real.log x := by
      rw [abs_of_nonneg hcorr.1]
      exact add_le_add hpsi hcorr.2
    _ = (1 / 1000000 : ℝ) * x / Real.log x := by ring

/-- Transfer Corollary 1.3 and equation (10.3) of Chirre and Helfgott,
arXiv:2512.15709v1, to the target theta estimate. Their psi estimates enter as hypotheses. -/
theorem theta_bound_of_psi_estimates
    (hmiddle : ∀ x : ℝ, Real.exp 100 < x → Real.log x ≤ 326 →
      |Chebyshev.psi x - x| ≤ Real.pi / (3 * 10 ^ 12) * x + 113.67 * √x)
    (htail : ∀ x : ℝ, 326 < Real.log x →
      |Chebyshev.psi x - x| ≤ 34.409 * x / (Real.log x) ^ 4) :
    ∀ x : ℝ, Real.exp 100 < x →
      |Chebyshev.theta x - x| ≤ (1 / 1000000 : ℝ) * x / Real.log x := by
  intro x hx
  apply theta_bound_of_psi_budget hx
  have hxpos := (Real.exp_pos 100).trans hx
  have hlog := log_gt_hundred hx
  have hlogpos : 0 < Real.log x := (by norm_num : (0 : ℝ) < 100).trans hlog
  apply (le_div_iff₀ hlogpos).2
  by_cases hmid : Real.log x ≤ 326
  · have hsqrt := (sqrt_log_and_correction_bounds hxpos hlog).1
    have hlinear : Real.pi / (3 * 10 ^ 12) * x * Real.log x ≤
        (4 / (3 * 10 ^ 12) * 326 : ℝ) * x := by
      calc
        Real.pi / (3 * 10 ^ 12) * x * Real.log x ≤ 4 / (3 * 10 ^ 12) * x * Real.log x := by
          gcongr
          exact Real.pi_lt_four.le
        _ ≤ 4 / (3 * 10 ^ 12) * x * 326 := by gcongr
        _ = (4 / (3 * 10 ^ 12) * 326 : ℝ) * x := by ring
    calc
      |Chebyshev.psi x - x| * Real.log x ≤
          (Real.pi / (3 * 10 ^ 12) * x + 113.67 * √x) * Real.log x :=
        mul_le_mul_of_nonneg_right (hmiddle x hx hmid) hlogpos.le
      _ ≤ (999 / 1000000000 : ℝ) * x := by
        linarith only [hlinear, hsqrt, hxpos.le]
  · have hc : (34.409 : ℝ) ≤ (999 / 1000000000 : ℝ) * (Real.log x) ^ 3 := by
      calc
        (34.409 : ℝ) ≤ (999 / 1000000000 : ℝ) * 326 ^ 3 := by norm_num
        _ ≤ (999 / 1000000000 : ℝ) * (Real.log x) ^ 3 := by
          gcongr
          exact le_of_not_ge hmid
    calc
      |Chebyshev.psi x - x| * Real.log x ≤ 34.409 * x / (Real.log x) ^ 4 * Real.log x :=
        mul_le_mul_of_nonneg_right (htail x (lt_of_not_ge hmid)) hlogpos.le
      _ = (34.409 * x) / (Real.log x) ^ 3 := by
        field_simp [hlogpos.ne']
      _ ≤ (999 / 1000000000 : ℝ) * x := by
        apply (div_le_iff₀ (pow_pos hlogpos 3)).2
        simpa only [mul_right_comm] using mul_le_mul_of_nonneg_right hc hxpos.le

end ChFormalization
