import BoxAverage
open MeasureTheory Finset
namespace MixedCircle
noncomputable section
set_option maxRecDepth 10000 in
theorem smooth_zero_eq_coeff (n : ℕ) :
    smooth 0 n = coeff (unit \ arcs 105) n := by
  simp only [smooth, coeff, outside, pow_zero, mul_one]

theorem complement_lower_coarse (n : ℕ) :
    -(117 * (H : ℝ)) ≤ coeff (unit \ arcs 105) n := by
  rw [← smooth_zero_eq_coeff n]
  have h := (smooth_bound 0 n)
  have h' : |smooth 0 n| ≤ 117 * (H : ℝ) := by
    simpa using h
  exact (neg_le_of_abs_le h')

theorem coarse_bound_gap :
    (H : ℝ) / 4 < 117 * (H : ℝ) := by
  norm_num [H]

/-- A two-point block can satisfy the average lower bound and the uniform
absolute bound while still containing a point below the target threshold.
Thus the box-average inequalities alone cannot imply the desired pointwise
minor-arc bound. -/
theorem average_not_pointwise :
    ∃ f : Fin 2 → ℝ,
      (-(18/1000 : ℝ) * (H : ℝ) ≤ (f 0 + f 1) / 2) ∧
      (∀ i, |f i| ≤ 117 * (H : ℝ)) ∧
      f 0 ≤ -(H : ℝ) / 4 := by
  refine ⟨fun i => if i = 0 then -(H : ℝ) else (H : ℝ), ?_, ?_, ?_⟩
  · norm_num [H]
  · intro i
    fin_cases i <;> norm_num [H]
  · norm_num [H]

end
end MixedCircle
