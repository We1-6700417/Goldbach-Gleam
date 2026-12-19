import MinorPhaseVariation
import NearbyGood

open MeasureTheory Finset
namespace MixedCircle
noncomputable section

/-- A pointwise minor-arc transfer theorem in the exact target notation.
It packages the only missing quantitative step in the nearby-good route: a
phase budget for the shift from `n` to `n+2*q`. -/
theorem target_of_phase_budget_and_nearby_good
    {n q : ℕ} (hn : n ∈ Finset.Icc L C)
    (hm : n + 2*q ∈ Finset.Icc L C)
    (h0 : IntegrableOn (fun t => integrand n t) outside)
    (h1 : IntegrableOn (fun t => integrand (n + 2*q) t) outside)
    {δ : ℝ}
    (hbudget : ∫ t in outside, ‖integrand n t‖ * ‖step t ^ q - 1‖ ≤ δ)
    (hgood : -(H : ℝ) / 4 + δ <
      coeff (arcs 1050 \ arcs 105) (n + 2*q) +
        coeff (unit \ arcs 1050) (n + 2*q)) :
    -(H : ℝ) / 4 <
      coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  have hgood' : -(H : ℝ) / 4 + δ < smooth 0 (n + 2*q) := by
    rw [← signed_expr_eq_smooth_zero hm]
    exact hgood
  have hsmall : -(H : ℝ) / 4 < smooth 0 n :=
    smooth_shift_transfer_of_phase_budget n q h0 h1 hbudget hgood'
  rw [signed_expr_eq_smooth_zero hn]
  exact hsmall

/-- The same transfer with a named positive margin. -/
theorem target_of_phase_budget_and_strict_good
    {n q : ℕ} (hn : n ∈ Finset.Icc L C)
    (hm : n + 2*q ∈ Finset.Icc L C)
    (h0 : IntegrableOn (fun t => integrand n t) outside)
    (h1 : IntegrableOn (fun t => integrand (n + 2*q) t) outside)
    {δ η : ℝ} (hη : δ ≤ η)
    (hbudget : ∫ t in outside, ‖integrand n t‖ * ‖step t ^ q - 1‖ ≤ δ)
    (hgood : -(H : ℝ) / 4 + η <
      coeff (arcs 1050 \ arcs 105) (n + 2*q) +
        coeff (unit \ arcs 1050) (n + 2*q)) :
    -(H : ℝ) / 4 <
      coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  apply target_of_phase_budget_and_nearby_good hn hm h0 h1 hbudget
  have hgood' := hgood
  rw [signed_expr_eq_smooth_zero hm] at hgood'
  linarith

end
end MixedCircle
