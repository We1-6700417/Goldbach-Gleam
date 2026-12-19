import MajorArcConditionalBridge
import MinorPhaseVariation
import MinorPhaseParameter
import NearbyGood

open MeasureTheory
namespace MixedCircle
noncomputable section

/-- The minor-arc route closes the target once a phase-sensitive transfer
budget is available from a nearby good value. -/
theorem signed_of_phase_budget {n : ℕ}
    (hn : n ∈ Finset.Icc L C) {q δ : ℕ}
    (hbudget : ∫ t in outside,
      ‖integrand n t‖ * ‖step t ^ q - 1‖ ≤ (δ : ℝ))
    (hgood : -(H : ℝ) / 4 + (δ : ℝ) < smooth 0 (n + 2*q)) :
    -(H : ℝ) / 4 <
      coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  have htransfer := smooth_shift_transfer_of_phase_budget n q
    (integrable_outside n) (integrable_outside (n + 2*q)) hbudget hgood
  rw [signed_expr_eq_smooth_zero hn]
  exact htransfer

/-- A joint closure theorem.  Either the major-arc plus pair-count route,
or the phase-sensitive minor-arc route, proves the finite-circle target. -/
theorem signed_of_three_route_inputs {n : ℕ}
    (hn : n ∈ Finset.Icc L C)
    (hcase :
      (∃ (model α ε P : ℝ),
        model ≤ α * (H : ℝ) ∧
        |coeff (arcs 105) n - model| < ε * (H : ℝ) ∧
        α + ε ≤ (73 / 100 : ℝ) ∧
        P ≤ ((pairs n).card : ℝ) ∧
        (48 / 100 : ℝ) * (H : ℝ) < (1737.08 : ℝ) * P) ∨
      (∃ (q δ : ℕ),
        (∫ t in outside,
          ‖integrand n t‖ * ‖step t ^ q - 1‖ ≤ (δ : ℝ)) ∧
        (-(H : ℝ) / 4 + (δ : ℝ) < smooth 0 (n + 2*q)))) :
    -(H : ℝ) / 4 <
      coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  rcases hcase with hmajor | hminor
  · rcases hmajor with ⟨model, α, ε, P, hmodel, herr, hsum, hpair, hpay⟩
    exact signed_of_model_error_and_pair_mass hn hmodel herr hsum hpair hpay
  · rcases hminor with ⟨q, δ, hbudget, hgood⟩
    exact signed_of_phase_budget hn hbudget hgood

end
end MixedCircle

