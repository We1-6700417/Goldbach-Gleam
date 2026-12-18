import BoxAverage
open MeasureTheory Finset
namespace MixedCircle
noncomputable section
set_option maxRecDepth 10000 in
theorem nearby_good (n : ℕ) :
    ∃ q ≤ 8 * (width - 1), -(H : ℝ) / 4 < smooth 0 (n + 2*q) := by
  obtain ⟨s, hs, hcard⟩ := many_smooth n
  have hpos : 0 < ((range width).filter fun j =>
      -(H : ℝ)/4 < smooth 0 (n+2*s+2*j)).card := by
    have hc : (0:ℕ) < 29600000000000 := by norm_num
    exact lt_of_lt_of_le hc hcard
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  have hj' := Finset.mem_filter.mp hj
  refine ⟨s+j, ?_, ?_⟩
  · have hjr := Finset.mem_range.mp hj'.1
    omega
  · have heq : n + 2 * s + 2 * j = n + 2 * (s + j) := by omega
    rw [← heq]
    exact hj'.2

theorem nearby_good_in_range {n : ℕ}
    (hn : n ∈ Finset.Icc L (C - 16 * (width - 1))) :
    ∃ m : ℕ, (m ∈ Finset.Icc L C) ∧ -(H : ℝ) / 4 < smooth 0 m := by
  obtain ⟨q, hq, hgood⟩ := nearby_good n
  have hq2 : 2*q ≤ 16 * (width - 1) := by nlinarith
  obtain ⟨hnL, hnU⟩ := Finset.mem_Icc.mp hn
  have hm : n + 2*q ∈ Finset.Icc L C := by
    apply Finset.mem_Icc.mpr
    constructor
    · omega
    · have hq2' : 2*q ≤ 16 * (width - 1) := by
        exact Nat.mul_le_mul_left 2 hq
      have hgap : 16 * (width - 1) ≤ C - L := by
        norm_num [width, C, L]
      omega
  exact ⟨n + 2*q, hm, hgood⟩

end
end MixedCircle
