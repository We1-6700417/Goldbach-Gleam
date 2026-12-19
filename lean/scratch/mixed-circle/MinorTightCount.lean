import MinorPhaseTightEnergy
import BoxAverage

open MeasureTheory Finset
namespace MixedCircle
noncomputable section

/- The exact Parseval energy bound gives a substantially tighter pointwise
   upper bound for the zero-th smoothed coefficient.  This is the input used
   below to improve the box-average counting certificate. -/
theorem smooth_zero_abs_le_tight (n : ℕ) :
    |smooth 0 n| ≤ 40 * (H : ℝ) := by
  have h := coeff_abs_le_tight_energy (unit \ arcs 105) n
    (by exact outside_sub) (measurableSet_Icc.diff (arcs_measurable 105))
  simpa [smooth, coeff, outside] using h

theorem smooth_zero_upper_tight (n : ℕ) :
    smooth 0 n ≤ 40 * (H : ℝ) :=
  (le_abs_self (smooth 0 n)).trans (smooth_zero_abs_le_tight n)

/- The same energy estimate propagates through every box power. -/
set_option maxRecDepth 100000 in
theorem smooth_bound_tight (k n : ℕ) :
    |smooth k n| ≤ (40 * (H : ℝ)) * (1/3)^k := by
  let f := fun t : ℝ => integrand n t * box t ^ k
  have hf : IntegrableOn f outside :=
    (show IntegrableOn f unit from (continuous_wave n k).integrableOn_Icc).mono_set
      outside_sub
  have hi : IntegrableOn (fun t : ℝ => ‖integrand n t‖) outside :=
    (integrable_outside n).norm
  calc
    |smooth k n| ≤ ‖∫ t in outside, f t‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ t in outside, ‖f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in outside, ‖integrand n t‖ * (1/3)^k := by
      apply setIntegral_mono_on hf.norm (hi.mul_const _) outside_meas
      intro t ht
      dsimp [f]
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (box_norm t ht) k) (norm_nonneg _)
    _ = (∫ t in outside, ‖integrand n t‖) * (1/3)^k :=
      integral_mul_const _ _
    _ ≤ (40 * (H : ℝ)) * (1/3)^k := by
      apply mul_le_mul_of_nonneg_right (integrand_norm_integral_bound_tight_energy n)
      positivity

open scoped Classical in
theorem count_from_average_tight (n : ℕ)
    (h : -(18/1000)*(H : ℝ) ≤ smooth 1 n) :
    86459627329192 ≤ ((range width).filter fun j =>
      -(H : ℝ)/4 < smooth 0 (n+2*j)).card := by
  have hu (j : ℕ) : smooth 0 (n+2*j) ≤ 40*(H : ℝ) :=
    smooth_zero_upper_tight (n+2*j)
  have hw : (0:ℝ) < width := by norm_num [width]
  rw [show (1 : ℕ) = 0+1 by rfl, smooth_succ, le_div_iff₀ hw] at h
  have hc := h.trans (count_above width (fun j => smooth 0 (n+2*j))
    (-(H : ℝ)/4) _ hu)
  generalize (((range width).filter fun j => -(H : ℝ)/4 < smooth 0 (n+2*j)).card) = r at hc ⊢
  suffices (86459627329192 : ℝ) ≤ r by exact_mod_cast this
  norm_num [H, width] at hc
  linarith

open scoped Classical in
theorem count_from_average_tight_strong (n : ℕ)
    (h : -(H : ℝ)/160 ≤ smooth 1 n) :
    90838509316770 ≤ ((range width).filter fun j =>
      -(H : ℝ)/4 < smooth 0 (n+2*j)).card := by
  have hu (j : ℕ) : smooth 0 (n+2*j) ≤ 40*(H : ℝ) :=
    smooth_zero_upper_tight (n+2*j)
  have hw : (0:ℝ) < width := by norm_num [width]
  rw [show (1 : ℕ) = 0+1 by rfl, smooth_succ, le_div_iff₀ hw] at h
  have hc := h.trans (count_above width (fun j => smooth 0 (n+2*j))
    (-(H : ℝ)/4) _ hu)
  generalize (((range width).filter fun j => -(H : ℝ)/4 < smooth 0 (n+2*j)).card) = r at hc ⊢
  suffices (90838509316770 : ℝ) ≤ r by exact_mod_cast this
  norm_num [H, width] at hc
  linarith

open scoped Classical in
theorem many_smooth_tight (n : ℕ) :
    ∃ s ≤ 7*(width-1), 90838509316770 ≤ ((range width).filter fun j =>
      -(H : ℝ)/4 < smooth 0 (n+2*s+2*j)).card := by
  have h : -(H : ℝ)/160 ≤ smooth 8 n := by
    apply le_trans _ (abs_le.mp (smooth_bound_tight 8 n)).1
    norm_num [H]
  obtain ⟨s,hs,hval⟩ := box_descent 7 n _ h
  exact ⟨s, hs, count_from_average_tight_strong _ hval⟩

#print axioms smooth_zero_abs_le_tight
#print axioms count_from_average_tight

end
end MixedCircle
