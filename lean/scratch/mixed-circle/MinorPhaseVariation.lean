import BoxAverage
open MeasureTheory Finset
namespace MixedCircle
noncomputable section

theorem step_pow_sub_one_norm_le_two (t : ℝ) (q : ℕ) :
    ‖step t ^ q - 1‖ ≤ 2 := by
  have hs : ‖step t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [norm_sub_rev]
  calc
    ‖(1 : ℂ) - step t ^ q‖ ≤ ‖(1 : ℂ)‖ + ‖step t ^ q‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_one, norm_pow, hs, one_pow]; norm_num

/- A phase-sensitive local bound.  The hypotheses isolate only the
integrability bookkeeping, while the right side retains the actual phase
factor `step t ^ q - 1`. -/
set_option maxRecDepth 20000 in
theorem smooth_shift_phase_bound_of_integrable (n q : ℕ)
    (h0 : IntegrableOn (fun t => integrand n t) outside)
    (h1 : IntegrableOn (fun t => integrand (n + 2*q) t) outside) :
    |smooth 0 (n + 2*q) - smooth 0 n| ≤
      ∫ t in outside, ‖integrand n t‖ * ‖step t ^ q - 1‖ := by
  have hi :
      (∫ t in outside, integrand (n+2*q) t) -
        (∫ t in outside, integrand n t) =
          ∫ t in outside, integrand n t * (step t ^ q - 1) := by
    rw [← integral_sub h1 h0]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [translate]
    ring
  rw [show smooth 0 (n+2*q) = (∫ t in outside, integrand (n+2*q) t).re by
      simp [smooth],
    show smooth 0 n = (∫ t in outside, integrand n t).re by simp [smooth]]
  rw [← Complex.sub_re, hi]
  calc
    |(∫ t in outside, integrand n t * (step t ^ q - 1)).re| ≤
        ‖∫ t in outside, integrand n t * (step t ^ q - 1)‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ∫ t in outside, ‖integrand n t * (step t ^ q - 1)‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ t in outside, ‖integrand n t‖ * ‖step t ^ q - 1‖ := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [norm_mul]

theorem smooth_shift_transfer_of_phase_budget (n q : ℕ)
    (h0 : IntegrableOn (fun t => integrand n t) outside)
    (h1 : IntegrableOn (fun t => integrand (n + 2*q) t) outside)
    {δ : ℝ}
    (hbudget : ∫ t in outside, ‖integrand n t‖ * ‖step t ^ q - 1‖ ≤ δ)
    (hgood : -(H : ℝ) / 4 + δ < smooth 0 (n + 2*q)) :
    -(H : ℝ) / 4 < smooth 0 n := by
  have hv := smooth_shift_phase_bound_of_integrable n q h0 h1
  have hv' : |smooth 0 (n + 2*q) - smooth 0 n| ≤ δ :=
    hv.trans hbudget
  have hupp : smooth 0 (n + 2*q) - smooth 0 n ≤ δ :=
    le_of_abs_le hv'
  linarith

theorem smooth_shift_zero_step (n : ℕ) :
    smooth 0 (n + 0) = smooth 0 n := by
  simp

theorem no_transfer_from_unquantified_good {δ : ℝ} (hδ : 0 < δ) :
    ∃ x y : ℝ,
      -(H : ℝ) / 4 < y ∧ |y - x| ≤ δ ∧ x ≤ -(H : ℝ) / 4 := by
  refine ⟨-(H : ℝ) / 4 - δ / 4, -(H : ℝ) / 4 + δ / 4, ?_, ?_, ?_⟩
  · linarith
  · rw [show (-(H : ℝ) / 4 + δ / 4) - (-(H : ℝ) / 4 - δ / 4) = δ / 2 by ring,
      abs_of_pos (by linarith)]
    linarith
  · linarith

end
end MixedCircle
