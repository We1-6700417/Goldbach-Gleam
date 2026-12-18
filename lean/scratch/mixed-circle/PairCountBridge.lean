import MixedOrthogonality

open MeasureTheory
namespace MixedCircle
noncomputable section

/- A numerical bridge isolating the remaining pointwise input.
   The count threshold is chosen just above (H/4)/1737.08. -/
theorem signed_of_major_upper_and_pair_count {n : ℕ}
    (hn : n ∈ Finset.Icc L C)
    (hmajor : coeff (arcs 105) n <
      (1737.08 : ℝ) * 143920000000000 + (H : ℝ) / 4)
    (hcard : (143920000000000 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  apply (count_thresholds hn).1
  calc
    coeff (arcs 105) n - (H : ℝ) / 4 <
        (1737.08 : ℝ) * 143920000000000 := by linarith
    _ ≤ (1737.08 : ℝ) * ((pairs n).card : ℝ) := by
      gcongr

end
end MixedCircle
