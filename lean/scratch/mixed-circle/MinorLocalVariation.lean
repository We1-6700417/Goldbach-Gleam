import BoxAverage
open MeasureTheory Finset
namespace MixedCircle
noncomputable section

set_option maxRecDepth 10000 in
theorem smooth_shift_diff_coarse (n q : ℕ) :
    |smooth 0 (n + 2*q) - smooth 0 n| ≤ 234 * (H : ℝ) := by
  have h₁ := smooth_bound 0 (n + 2*q)
  have h₂ := smooth_bound 0 n
  have h₁' : |smooth 0 (n + 2*q)| ≤ 117 * (H : ℝ) := by
    simpa using h₁
  have h₂' : |smooth 0 n| ≤ 117 * (H : ℝ) := by
    simpa using h₂
  calc
    |smooth 0 (n + 2*q) - smooth 0 n| ≤
        |smooth 0 (n + 2*q)| + |smooth 0 n| := abs_sub _ _
    _ ≤ 234 * (H : ℝ) := by linarith

theorem smooth_shift_transfer {n m : ℕ} {δ : ℝ}
    (hvar : |smooth 0 m - smooth 0 n| ≤ δ)
    (hgood : -(H : ℝ) / 4 + δ < smooth 0 m) :
    -(H : ℝ) / 4 < smooth 0 n := by
  have hupp : smooth 0 m - smooth 0 n ≤ δ :=
    (le_of_abs_le hvar)
  linarith

theorem coarse_transfer_threshold_impossible (n m : ℕ)
    (hgood : -(H : ℝ) / 4 + 234 * (H : ℝ) < smooth 0 m) : False := by
  have hu := smooth_bound 0 m
  have hu' : smooth 0 m ≤ 117 * (H : ℝ) :=
    (le_abs_self _).trans (by simpa using hu)
  norm_num [H] at hgood hu'
  linarith

end
end MixedCircle
