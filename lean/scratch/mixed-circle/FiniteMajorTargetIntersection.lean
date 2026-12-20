import MixedOrthogonality

namespace MixedCircle

/- The finite major-arc modules whose explicit hypotheses start at
   `4 * 10^18` can meet the present target interval only at its right
   endpoint.  This is a numerical interface fact, independent of any arc
   estimate. -/
theorem target_intersection_four_e18 {n : ℕ}
    (hn : n ∈ Finset.Icc L C) :
    (4000000000000000000 ≤ n ↔ n = C) := by
  obtain ⟨hnL, hnC⟩ := Finset.mem_Icc.mp hn
  constructor
  · have hC : C = 4000000000000000000 := by norm_num [C]
    omega
  · intro h
    simpa [h, C]

theorem target_endpoint_not_multiple_thirty :
    ¬ (30 : ℕ) ∣ C := by
  norm_num [C]

theorem target_interval_has_no_point_for_fixed_model_bounds
    {n : ℕ} (hn : n ∈ Finset.Icc L C) :
    ¬ (4000000000000000000 ≤ n ∧ 30 ∣ n) := by
  intro h
  have heq : n = C := (target_intersection_four_e18 hn).mp h.1
  exact target_endpoint_not_multiple_thirty (heq ▸ h.2)

#print axioms target_intersection_four_e18
#print axioms target_endpoint_not_multiple_thirty
#print axioms target_interval_has_no_point_for_fixed_model_bounds

end MixedCircle
