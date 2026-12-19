import NearbyGood
open MeasureTheory Finset
namespace MixedCircle
noncomputable section

/-! The averaging certificate gives good points on either side of a target,
    away from the two boundary strips.  This is still an existence statement
    for a nearby point, not a pointwise estimate at the target itself. -/
set_option maxRecDepth 10000 in
theorem nearby_good_below_target {n : ℕ}
    (hn : n ∈ Finset.Icc (L + 16 * (width - 1)) C) :
    ∃ m : ℕ, m ∈ Finset.Icc L C ∧ m ≤ n ∧
      -(H : ℝ) / 4 < smooth 0 m := by
  obtain ⟨hnlo, hnhi⟩ := Finset.mem_Icc.mp hn
  let n₀ := n - 16 * (width - 1)
  have hD : 16 * (width - 1) ≤ n := by omega
  have hn₀L : L ≤ n₀ := by
    dsimp [n₀]
    exact (Nat.le_sub_iff_add_le hD).mpr hnlo
  have hn₀hi : n₀ ≤ C - 16 * (width - 1) := by
    dsimp [n₀]
    omega
  have hn₀ : n₀ ∈ Finset.Icc L (C - 16 * (width - 1)) :=
    Finset.mem_Icc.mpr ⟨hn₀L, hn₀hi⟩
  obtain ⟨q, hq, hgood⟩ := nearby_good n₀
  let m := n₀ + 2*q
  have hmrange : m ∈ Finset.Icc L C := by
    dsimp [m]
    apply Finset.mem_Icc.mpr
    constructor
    · exact hn₀L.trans (Nat.le_add_right _ _)
    · have hshift : 2*q ≤ 16 * (width - 1) := by
        calc
          2*q ≤ 2 * (8 * (width - 1)) := Nat.mul_le_mul_left 2 hq
          _ = 16 * (width - 1) := by ring
      have hcap : 16 * (width - 1) ≤ C := by norm_num [width, C]
      have hupper : n₀ + 16 * (width - 1) ≤ C := by
        exact (Nat.le_sub_iff_add_le hcap).mp hn₀hi
      omega
  have hmq : m ≤ n := by
    dsimp [m, n₀]
    have hshift : 2*q ≤ 16 * (width - 1) := by
      calc
        2*q ≤ 2 * (8 * (width - 1)) := Nat.mul_le_mul_left 2 hq
        _ = 16 * (width - 1) := by ring
    omega
  refine ⟨m, hmrange, hmq, ?_⟩
  exact hgood

end
end MixedCircle
