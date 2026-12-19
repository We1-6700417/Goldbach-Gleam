import NearbyGood
open MeasureTheory Finset
namespace MixedCircle
noncomputable section

private theorem gap_le_range_all : 16 * (width - 1) ≤ C - L := by
  norm_num [width, C, L]

set_option maxRecDepth 10000 in
theorem nearby_good_all_range {n : ℕ}
    (hn : n ∈ Finset.Icc L C) :
    ∃ m : ℕ, m ∈ Finset.Icc L C ∧
      m ≤ n + 16 * (width - 1) ∧
      n ≤ m + 16 * (width - 1) ∧
      -(H : ℝ) / 4 < smooth 0 m := by
  obtain ⟨hnL, hnC⟩ := Finset.mem_Icc.mp hn
  have hgap := gap_le_range_all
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
    refine ⟨n + 2*q, hm, ?_, ?_, hgood⟩ <;> omega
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
    refine ⟨n₀ + 2*q, hm, ?_, ?_, hgood⟩ <;> dsimp [n₀] <;> omega

end
end MixedCircle
