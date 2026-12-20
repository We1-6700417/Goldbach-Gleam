import MinorPhaseVariation

open MeasureTheory
namespace MixedCircle
noncomputable section

/-- If the target coefficient is at or below `-H/4`, while a shifted
coefficient is above `-H/4 + δ`, then the phase-weighted transfer budget must
be strictly larger than `δ`.  This is the contrapositive of the phase-budget
transfer theorem and records the exact missing input for route three. -/
theorem phase_budget_strict_of_bad_target {n q : ℕ} {δ : ℝ}
    (h0 : IntegrableOn (fun t => integrand n t) outside)
    (h1 : IntegrableOn (fun t => integrand (n + 2*q) t) outside)
    (hbad : smooth 0 n ≤ -(H : ℝ) / 4)
    (hgood : -(H : ℝ) / 4 + δ < smooth 0 (n + 2*q)) :
    ¬ (∫ t in outside, ‖integrand n t‖ * ‖step t ^ q - 1‖ ≤ δ) := by
  intro hbudget
  have htransfer := smooth_shift_transfer_of_phase_budget n q h0 h1 hbudget hgood
  linarith

/-- A strict pointwise target proof therefore needs a phase budget below the
available gap to the shifted good value. -/
theorem phase_budget_needed_for_threshold {n q : ℕ} {δ : ℝ}
    (h0 : IntegrableOn (fun t => integrand n t) outside)
    (h1 : IntegrableOn (fun t => integrand (n + 2*q) t) outside)
    (hbad : smooth 0 n ≤ -(H : ℝ) / 4)
    (hgood : -(H : ℝ) / 4 + δ < smooth 0 (n + 2*q)) :
    δ < ∫ t in outside, ‖integrand n t‖ * ‖step t ^ q - 1‖ := by
  by_contra h
  exact phase_budget_strict_of_bad_target h0 h1 hbad hgood (le_of_not_gt h)

#print axioms phase_budget_strict_of_bad_target
#print axioms phase_budget_needed_for_threshold

end
end MixedCircle
