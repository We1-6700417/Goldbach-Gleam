import BoxAverage

namespace MixedCircle
noncomputable section

/-! The available uniform energy estimate gives only a very coarse modulus of
    continuity in the target index.  This is far too large for transferring a
    `-H/4` bound from a nearby point. -/
theorem smooth_difference_coarse (n m : ℕ) :
    |smooth 0 n - smooth 0 m| ≤ 234 * (H : ℝ) := by
  have hn : |smooth 0 n| ≤ 117 * (H : ℝ) := by
    simpa [pow_zero] using (smooth_bound 0 n)
  have hm : |smooth 0 m| ≤ 117 * (H : ℝ) := by
    simpa [pow_zero] using (smooth_bound 0 m)
  calc
    |smooth 0 n - smooth 0 m| ≤ |smooth 0 n| + |smooth 0 m| := abs_sub _ _
    _ ≤ 234 * (H : ℝ) := by linarith

theorem smooth_difference_coarse_numeric (n m : ℕ) :
    |smooth 0 n - smooth 0 m| ≤ 234000000000000000000 := by
  have h := smooth_difference_coarse n m
  norm_num [H] at h ⊢
  exact h

end
end MixedCircle
