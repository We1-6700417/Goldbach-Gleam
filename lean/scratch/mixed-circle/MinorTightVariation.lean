import MinorTightCount

open MeasureTheory Finset
namespace MixedCircle
noncomputable section

theorem smooth_shift_diff_tight_energy (n q : ℕ) :
    |smooth 0 (n + 2*q) - smooth 0 n| ≤ 80 * (H : ℝ) := by
  have hv := smooth_shift_phase_bound_of_integrable n q
    (integrable_outside n) (integrable_outside (n + 2*q))
  exact hv.trans (phase_budget_tight_energy n q)

theorem tight_transfer_margin_impossible (m : ℕ)
    (hgood : -(H : ℝ)/4 + 80*(H : ℝ) < smooth 0 m) : False := by
  have hu := smooth_zero_upper_tight m
  linarith

#print axioms smooth_shift_diff_tight_energy

end
end MixedCircle
