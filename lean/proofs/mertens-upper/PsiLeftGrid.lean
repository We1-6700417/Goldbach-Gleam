import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MertensPsiLeftGrid

private theorem one_million_le_sqrt {x : ℝ} (hx : 10 ^ 12 ≤ x) :
    1000000 ≤ Real.sqrt x := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000000)]
  apply Real.sqrt_le_sqrt
  simpa only [show (1000000 : ℝ) ^ 2 = 10 ^ 12 by norm_num]

private theorem sqrt_allowance {x : ℝ} (hx : 10 ^ 12 ≤ x) :
    (5.716 : ℝ) * Real.sqrt x ≤ (6836e-9 : ℝ) * x - 1.12 * Real.sqrt x := by
  have hx0 : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 10 ^ 12).trans hx
  have hroot := one_million_le_sqrt hx
  have hlinear : (5.716 : ℝ) ≤ 6836e-9 * Real.sqrt x - 1.12 := by linarith
  calc
    (5.716 : ℝ) * Real.sqrt x ≤ (6836e-9 * Real.sqrt x - 1.12) * Real.sqrt x :=
      mul_le_mul_of_nonneg_right hlinear (Real.sqrt_nonneg x)
    _ = 6836e-9 * x - 1.12 * Real.sqrt x := by
      nlinarith only [Real.sq_sqrt hx0]

/-- Büthe's absolute estimate, if supplied, implies the desired one-sided bound. -/
theorem psi_upper_of_buthe_bound {x : ℝ} (hx : (10 : ℝ) ^ 12 ≤ x)
    (hButhe : |x - Chebyshev.psi x| ≤ 0.94 * Real.sqrt x) :
    Chebyshev.psi x - x ≤ (6836e-9 : ℝ) * x - 1.12 * Real.sqrt x := by
  have hSign := (abs_le.mp hButhe).1
  have hCompare := mul_le_mul_of_nonneg_right (by norm_num : (0.94 : ℝ) ≤ 5.716)
    (Real.sqrt_nonneg x)
  linarith only [hSign, hCompare, sqrt_allowance hx]

/-- Bounds on the 2501 grid points certify the entire real left slab. -/
theorem left_slab_of_grid
    (hGrid : ∀ k : ℕ, k ≤ 2500 →
      Chebyshev.psi (1000000000000 + 4000000 * (k : ℝ)) -
        (1000000000000 + 4000000 * (k : ℝ)) ≤ 1716000)
    {x : ℝ} (hlo : 1000000000000 ≤ x) (hhi : x ≤ 1010000000000) :
    Chebyshev.psi x - x ≤ 6836e-9 * x - 1.12 * Real.sqrt x := by
  let k : ℕ := ⌈(x - 1000000000000) / 4000000⌉₊
  have hk : k ≤ 2500 := Nat.ceil_le.mpr (by linarith)
  have hxk : x ≤ 1000000000000 + 4000000 * (k : ℝ) := by
    have h := Nat.le_ceil ((x - 1000000000000) / 4000000)
    change (x - 1000000000000) / 4000000 ≤ (k : ℝ) at h
    linarith
  have hgap : 1000000000000 + 4000000 * (k : ℝ) - x ≤ 4000000 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (x - 1000000000000) / 4000000 by linarith)
    change (k : ℝ) < (x - 1000000000000) / 4000000 + 1 at h
    linarith
  have hloPow : (10 : ℝ) ^ 12 ≤ x := by simpa only [show (10 : ℝ) ^ 12 = 1000000000000 by norm_num] using hlo
  have hConst := mul_le_mul_of_nonneg_left (one_million_le_sqrt hloPow) (by norm_num : (0 : ℝ) ≤ 5.716)
  have hbudget := sqrt_allowance hloPow
  linarith only [hGrid k hk, Chebyshev.psi_mono hxk, hgap, hConst, hbudget]

end MertensPsiLeftGrid
