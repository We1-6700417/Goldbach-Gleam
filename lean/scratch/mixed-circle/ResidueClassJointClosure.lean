import MajorArcTightBudget
import MajorArcTightTable

namespace MixedCircle
noncomputable section

/-!
This theorem packages the eight small-prime divisibility classes into one
conditional closure.  It is an interface theorem only: each branch still
requires its own pointwise major-arc estimate and prescribed-window pair
count.  The case split makes the singular-series dependence explicit.
-/
theorem signed_of_residue_class_inputs {n : ℕ}
    (hn : n ∈ Finset.Icc L C)
    (hnone : ¬ 3 ∣ n → ¬ 5 ∣ n → ¬ 7 ∣ n →
      coeff (arcs 105) n < (1148820 / 1000000 : ℝ) * H ∧
      (517432000000000 : ℝ) ≤ ((pairs n).card : ℝ))
    (h3 : 3 ∣ n → ¬ 5 ∣ n → ¬ 7 ∣ n →
      coeff (arcs 105) n < (2081555 / 1000000 : ℝ) * H ∧
      (1054387247564879 : ℝ) ≤ ((pairs n).card : ℝ))
    (h5 : ¬ 3 ∣ n → 5 ∣ n → ¬ 7 ∣ n →
      coeff (arcs 105) n < (1427133 / 1000000 : ℝ) * H ∧
      (677650424850900 : ℝ) ≤ ((pairs n).card : ℝ))
    (h35 : 3 ∣ n → 5 ∣ n → ¬ 7 ∣ n →
      coeff (arcs 105) n < (2580590 / 1000000 : ℝ) * H ∧
      (1341671080203560 : ℝ) ≤ ((pairs n).card : ℝ))
    (h7 : ¬ 3 ∣ n → ¬ 5 ∣ n → 7 ∣ n →
      coeff (arcs 105) n < (1306533 / 1000000 : ℝ) * H ∧
      (608223570589726 : ℝ) ≤ ((pairs n).card : ℝ))
    (h37 : 3 ∣ n → ¬ 5 ∣ n → 7 ∣ n →
      coeff (arcs 105) n < (2370512 / 1000000 : ℝ) * H ∧
      (1220733644967417 : ℝ) ≤ ((pairs n).card : ℝ))
    (h57 : ¬ 3 ∣ n → 5 ∣ n → 7 ∣ n →
      coeff (arcs 105) n < (1629466 / 1000000 : ℝ) * H ∧
      (794129228360237 : ℝ) ≤ ((pairs n).card : ℝ))
    (h357 : 3 ∣ n → 5 ∣ n → 7 ∣ n →
      coeff (arcs 105) n < (2956791 / 1000000 : ℝ) * H ∧
      (1558241992308933 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 <
      coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  by_cases h3d : 3 ∣ n
  · by_cases h5d : 5 ∣ n
    · by_cases h7d : 7 ∣ n
      · rcases h357 h3d h5d h7d with ⟨hm, hp⟩
        exact signed_of_class_357_tight hn hm hp
      · rcases h35 h3d h5d h7d with ⟨hm, hp⟩
        exact signed_of_class_35_tight hn hm hp
    · by_cases h7d : 7 ∣ n
      · rcases h37 h3d h5d h7d with ⟨hm, hp⟩
        exact signed_of_class_37_tight hn hm hp
      · rcases h3 h3d h5d h7d with ⟨hm, hp⟩
        exact signed_of_class_3_tight hn hm hp
  · by_cases h5d : 5 ∣ n
    · by_cases h7d : 7 ∣ n
      · rcases h57 h3d h5d h7d with ⟨hm, hp⟩
        exact signed_of_class_57_tight hn hm hp
      · rcases h5 h3d h5d h7d with ⟨hm, hp⟩
        exact signed_of_class_5_tight hn hm hp
    · by_cases h7d : 7 ∣ n
      · rcases h7 h3d h5d h7d with ⟨hm, hp⟩
        exact signed_of_class_7_tight hn hm hp
      · rcases hnone h3d h5d h7d with ⟨hm, hp⟩
        exact signed_of_class_none_tight hn hm hp

#print axioms signed_of_residue_class_inputs

end
end MixedCircle
