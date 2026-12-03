import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MertensOldBoxMass

private theorem log_scale_lower : (45 / 4 : ℝ) ≤ Real.log (1000000 / 12) := by
  apply (Real.le_log_iff_exp_le (by norm_num)).2
  have hpow : Real.exp 11 = (Real.exp 1) ^ (11 : ℕ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hone : Real.exp 1 ≤ (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hquarter : Real.exp (1 / 4) ≤ (4 / 3 : ℝ) := by
    calc
      _ ≤ 1 / (1 - (1 / 4 : ℝ)) :=
        Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ = _ := by norm_num
  calc
    Real.exp (45 / 4) = Real.exp 11 * Real.exp (1 / 4) := by rw [← Real.exp_add]; norm_num
    _ ≤ (2.72 : ℝ) ^ (11 : ℕ) * (4 / 3) := by
      rw [hpow]
      exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le hone 11) hquarter
        (Real.exp_pos _).le (by positivity)
    _ ≤ 1000000 / 12 := by norm_num

private theorem exponential_quadratic_lower (u : ℝ) :
    (75 : ℝ) ≤ u ^ 2 / 2 + 1000000 * Real.exp (-u) := by
  let a := Real.log (1000000 / 12 : ℝ)
  have ha : 45 / 4 ≤ a := log_scale_lower
  have hea : Real.exp a = 1000000 / 12 := Real.exp_log (by norm_num)
  have he : 12 * Real.exp (a - u) = 1000000 * Real.exp (-u) := by
    rw [sub_eq_add_neg, Real.exp_add, hea]
    ring
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - u)) (by norm_num : (0 : ℝ) ≤ 12)
  rw [he] at h
  nlinarith only [h, ha, sq_nonneg (u - 12)]

/-- The 0.32 spectral majorant demands more than 17.31 units of phase gain in this
window, even if the prime-power and integrated-tail costs are omitted. -/
theorem requirement_lower {x lam : ℝ} (hx : (10 : ℝ) ^ 12 ≤ x)
    (hx' : x ≤ 1010000000000) (hlam : 1 < lam) :
    (17.31 : ℝ) <
      lam / (lam - 1 / 2) *
        (Real.log ((lam - 1 / 2) / Real.pi) ^ 2 / (2 * Real.pi) + 0.32) +
      √x / (lam - 1) - 6836e-9 * √x := by
  let u := Real.log ((lam - 1 / 2) / Real.pi)
  have hden : 0 < lam - 1 := sub_pos.mpr hlam
  have hden' : 0 < lam - 1 / 2 := by linarith
  have he : Real.exp u = (lam - 1 / 2) / Real.pi :=
    Real.exp_log (div_pos hden' Real.pi_pos)
  have hmix : 75 / Real.pi ≤ u ^ 2 / (2 * Real.pi) + 1000000 / (lam - 1 / 2) := by
    calc
      _ ≤ (u ^ 2 / 2 + 1000000 * Real.exp (-u)) / Real.pi :=
        div_le_div_of_nonneg_right (exponential_quadratic_lower u) Real.pi_pos.le
      _ = _ := by
        rw [Real.exp_neg, he]
        field_simp [Real.pi_ne_zero, hden'.ne']
  have hslo : (1000000 : ℝ) ≤ √x :=
    Real.le_sqrt_of_sq_le (by norm_num at hx ⊢; exact hx)
  have hshi : √x ≤ (1005000 : ℝ) :=
    (Real.sqrt_le_left (by norm_num)).2 (hx'.trans (by norm_num))
  have hrec : 1000000 / (lam - 1 / 2) ≤ √x / (lam - 1) :=
    (div_le_div_of_nonneg_left (by norm_num) hden (by linarith)).trans
      (div_le_div_of_nonneg_right hslo hden.le)
  have hfactor : 1 ≤ lam / (lam - 1 / 2) := (one_le_div hden').2 (by linarith)
  have hmajor : u ^ 2 / (2 * Real.pi) + 0.32 ≤
      lam / (lam - 1 / 2) * (u ^ 2 / (2 * Real.pi) + 0.32) :=
    le_mul_of_one_le_left (by positivity) hfactor
  have hpi : Real.pi ≤ (22 / 7 : ℝ) := by linarith [Real.pi_lt_d4]
  have hpib : (75 : ℝ) / (22 / 7) ≤ 75 / Real.pi :=
    div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpi
  have hnum : (17.31 : ℝ) < 75 / (22 / 7) + 0.32 - 6836e-9 * 1005000 := by norm_num
  change (17.31 : ℝ) < lam / (lam - 1 / 2) * (u ^ 2 / (2 * Real.pi) + 0.32) +
    √x / (lam - 1) - 6836e-9 * √x
  linarith only [hmix, hshi, hrec, hmajor, hpib, hnum]

/-- Given the inverse-height mass bound from the old zero boxes, their gain cannot
meet the spectral requirement for any allowed smoothing parameter in this window. -/
theorem old_box_gain_insufficient {x lam gain : ℝ} (hx : (10 : ℝ) ^ 12 ≤ x)
    (hx' : x ≤ 1010000000000) (hlam : 250000 ≤ lam)
    (hmass : gain ≤ lam / (lam - 1 / 2) * (17232147611669 / 1000000000000)) :
    gain < 17.233 ∧ (17.31 : ℝ) <
      lam / (lam - 1 / 2) *
        (Real.log ((lam - 1 / 2) / Real.pi) ^ 2 / (2 * Real.pi) + 0.32) +
      √x / (lam - 1) - 6836e-9 * √x := by
  have hfactor : lam / (lam - 1 / 2) ≤ (500000 / 499999 : ℝ) := by
    apply (div_le_div_iff₀ (by linarith : 0 < lam - 1 / 2) (by norm_num : (0 : ℝ) < 499999)).2
    linarith only [hlam]
  refine ⟨hmass.trans_lt ?_, requirement_lower hx hx' (by linarith)⟩
  calc
    _ ≤ (500000 / 499999 : ℝ) * (17232147611669 / 1000000000000) :=
      mul_le_mul_of_nonneg_right hfactor (by norm_num)
    _ < 17.233 := by norm_num

end MertensOldBoxMass
