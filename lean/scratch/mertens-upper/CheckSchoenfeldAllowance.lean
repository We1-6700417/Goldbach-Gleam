import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

example :
    let x : ℝ := (1500000 : ℝ) ^ 2
    10 ^ 12 < x ∧ x ≤ Real.exp 100 ∧
      (6836e-9 : ℝ) / Real.log x <
        (3 * Real.log x + 6) / (8 * Real.pi * Real.sqrt x) := by
  dsimp only
  let x : ℝ := (1500000 : ℝ) ^ 2
  change (10 : ℝ) ^ 12 < x ∧ x ≤ Real.exp 100 ∧ _
  have hx : 0 < x := by norm_num [x]
  have hx12 : (10 : ℝ) ^ 12 < x := by norm_num [x]
  have hexpNat (n : ℕ) : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  have hpow27 : Real.exp 27 = Real.exp 1 ^ 27 := by exact_mod_cast hexpNat 27
  have hexp27 : Real.exp 27 ≤ x := by
    rw [hpow27]
    calc
      Real.exp 1 ^ 27 ≤ (2.72 : ℝ) ^ 27 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
      _ ≤ x := by norm_num [x]
  have hlog : 27 ≤ Real.log x := (Real.le_log_iff_exp_le hx).2 hexp27
  have hx100 : x ≤ Real.exp 100 := by
    have hpow100 : Real.exp 100 = Real.exp 1 ^ 100 := by exact_mod_cast hexpNat 100
    rw [hpow100]
    calc
      x ≤ (2 : ℝ) ^ 100 := by norm_num [x]
      _ ≤ Real.exp 1 ^ 100 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  refine ⟨hx12, hx100, ?_⟩
  have hroot : Real.sqrt x = 1500000 := Real.sqrt_sq (by norm_num)
  have hlogpos : 0 < Real.log x := by linarith
  rw [hroot, div_lt_div_iff₀ hlogpos (by positivity)]
  change (6836e-9 : ℝ) * (8 * Real.pi * 1500000) < (3 * Real.log x + 6) * Real.log x
  have hp : Real.pi < 4 := by linarith [Real.pi_lt_d2]
  have hleft : (6836e-9 : ℝ) * (8 * Real.pi * 1500000) < 330 := by linarith
  have hright : (2349 : ℝ) ≤ (3 * Real.log x + 6) * Real.log x := by
    have hfirst : (87 : ℝ) ≤ 3 * Real.log x + 6 := by linarith
    calc
      (2349 : ℝ) = 87 * 27 := by norm_num
      _ ≤ (3 * Real.log x + 6) * Real.log x :=
        mul_le_mul hfirst hlog (by norm_num) (by linarith)
  exact hleft.trans (lt_of_lt_of_le (by norm_num) hright)
