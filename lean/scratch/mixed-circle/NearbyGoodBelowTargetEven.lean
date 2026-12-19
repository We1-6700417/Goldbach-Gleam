import NearbyGoodBelowTargetFixed
open MeasureTheory Finset
namespace MixedCircle
noncomputable section

set_option maxRecDepth 10000 in
theorem nearby_good_below_target_fixed_even {n : ℕ}
    (hn : n ∈ Finset.Icc (L + 16 * (width - 1)) C) (he : Even n) :
    ∃ m : ℕ, m ∈ Finset.Icc L C ∧ m ≤ n ∧ Even m ∧
      -(H : ℝ) / 4 <
        coeff (arcs 1050 \ arcs 105) m + coeff (unit \ arcs 1050) m := by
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
    · omega
    · have hshift : 2*q ≤ 16 * (width - 1) := by
        exact Nat.mul_le_mul_left 2 hq
      have hcap : 16 * (width - 1) ≤ C := by norm_num [width, C]
      have hupper : n₀ + 16 * (width - 1) ≤ C :=
        (Nat.le_sub_iff_add_le hcap).mp hn₀hi
      omega
  have hmq : m ≤ n := by
    dsimp [m, n₀]
    have hshift : 2*q ≤ 16 * (width - 1) := by
      exact Nat.mul_le_mul_left 2 hq
    omega
  have hD_even : Even (16 * (width - 1)) := by
    refine ⟨8 * (width - 1), by ring⟩
  have hn₀_even : Even n₀ := by
    apply (Nat.even_sub hD).2
    constructor
    · exact fun _ => hD_even
    · exact fun _ => he
  have hm_even : Even m := by
    dsimp [m]
    exact Even.add hn₀_even (even_two_mul q)
  refine ⟨m, hmrange, hmq, hm_even, ?_⟩
  rw [signed_expr_eq_smooth_zero hmrange]
  exact hgood

end
end MixedCircle
