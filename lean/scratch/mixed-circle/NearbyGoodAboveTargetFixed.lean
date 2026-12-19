import NearbyGood
open MeasureTheory Finset
namespace MixedCircle
noncomputable section

set_option maxRecDepth 10000 in
theorem nearby_good_above_target_fixed {n : ℕ}
    (hn : n ∈ Finset.Icc L (C - 16 * (width - 1))) :
    ∃ m : ℕ, m ∈ Finset.Icc L C ∧ n ≤ m ∧
      -(H : ℝ) / 4 < smooth 0 m := by
  obtain ⟨hnL, hnU⟩ := Finset.mem_Icc.mp hn
  obtain ⟨q, hq, hgood⟩ := nearby_good n
  let m := n + 2*q
  have hmrange : m ∈ Finset.Icc L C := by
    dsimp [m]
    apply Finset.mem_Icc.mpr
    constructor
    · omega
    · have hshift : 2*q ≤ 16 * (width - 1) := by
        exact Nat.mul_le_mul_left 2 hq
      have hcap : 16 * (width - 1) ≤ C := by
        norm_num [width, C]
      have hupper : n + 16 * (width - 1) ≤ C := by
        exact (Nat.le_sub_iff_add_le hcap).mp hnU
      omega
  have hnm : n ≤ m := by
    dsimp [m]
    omega
  exact ⟨m, hmrange, hnm, hgood⟩

end
end MixedCircle
