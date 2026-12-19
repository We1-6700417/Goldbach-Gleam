import NearbyGoodAllRange
open MeasureTheory Finset
namespace MixedCircle
noncomputable section

set_option maxRecDepth 10000 in
theorem nearby_good_all_range_even {n : ℕ}
    (hn : n ∈ Finset.Icc L C) (he : Even n) :
    ∃ m : ℕ, m ∈ Finset.Icc L C ∧ Even m ∧
      m ≤ n + 16 * (width - 1) ∧
      n ≤ m + 16 * (width - 1) ∧
      -(H : ℝ) / 4 <
        coeff (arcs 1050 \ arcs 105) m + coeff (unit \ arcs 1050) m := by
  obtain ⟨hnL, hnC⟩ := Finset.mem_Icc.mp hn
  have hgap : 16 * (width - 1) ≤ C - L := by
    norm_num [width, C, L]
  by_cases hlo : n ≤ C - 16 * (width - 1)
  · obtain ⟨q, hq, hgood⟩ := nearby_good n
    have hm : n + 2*q ∈ Finset.Icc L C := by
      apply Finset.mem_Icc.mpr
      constructor
      · omega
      · have hshift : 2*q ≤ 16 * (width - 1) :=
          Nat.mul_le_mul_left 2 hq
        have hcap : 16 * (width - 1) ≤ C := by norm_num [width, C]
        have hupper : n + 16 * (width - 1) ≤ C :=
          (Nat.le_sub_iff_add_le hcap).mp hlo
        omega
    have hm_even : Even (n + 2*q) := by
      exact Even.add he (even_two_mul q)
    refine ⟨n + 2*q, hm, hm_even, ?_, ?_, ?_⟩ <;> try omega
    rw [signed_expr_eq_smooth_zero hm]
    exact hgood
  · let n₀ := C - 16 * (width - 1)
    have hn₀ : n₀ ∈ Finset.Icc L (C - 16 * (width - 1)) := by
      dsimp [n₀]
      apply Finset.mem_Icc.mpr
      constructor
      · norm_num [width, C, L]
      · rfl
    obtain ⟨q, hq, hgood⟩ := nearby_good n₀
    have hm : n₀ + 2*q ∈ Finset.Icc L C := by
      apply Finset.mem_Icc.mpr
      constructor
      · omega
      · have hshift : 2*q ≤ 16 * (width - 1) :=
          Nat.mul_le_mul_left 2 hq
        have hcap : 16 * (width - 1) ≤ C := by norm_num [width, C]
        have hupper : n₀ + 16 * (width - 1) ≤ C := by
          dsimp [n₀]
          exact (Nat.le_sub_iff_add_le hcap).mp (Nat.le_refl _)
        omega
    have hn₀_even : Even n₀ := by
      refine ⟨1880000000000000008, ?_⟩
      dsimp [n₀]
      norm_num [C, width]
    have hm_even : Even (n₀ + 2*q) :=
      Even.add hn₀_even (even_two_mul q)
    refine ⟨n₀ + 2*q, hm, hm_even, ?_, ?_, ?_⟩ <;>
      try (dsimp [n₀] <;> omega)
    rw [signed_expr_eq_smooth_zero hm]
    exact hgood

end
end MixedCircle
