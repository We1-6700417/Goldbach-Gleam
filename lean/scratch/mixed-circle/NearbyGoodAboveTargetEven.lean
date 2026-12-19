import NearbyGoodAboveTargetFixed
open MeasureTheory Finset
namespace MixedCircle
noncomputable section

set_option maxRecDepth 10000 in
theorem nearby_good_above_target_fixed_even {n : ℕ}
    (hn : n ∈ Finset.Icc L (C - 16 * (width - 1))) (he : Even n) :
    ∃ m : ℕ, m ∈ Finset.Icc L C ∧ n ≤ m ∧ Even m ∧
      -(H : ℝ) / 4 <
        coeff (arcs 1050 \ arcs 105) m + coeff (unit \ arcs 1050) m := by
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
      have hcap : 16 * (width - 1) ≤ C := by norm_num [width, C]
      have hupper : n + 16 * (width - 1) ≤ C :=
        (Nat.le_sub_iff_add_le hcap).mp hnU
      omega
  have hnm : n ≤ m := by
    dsimp [m]
    omega
  have hm_even : Even m := by
    dsimp [m]
    exact Even.add he (even_two_mul q)
  refine ⟨m, hmrange, hnm, hm_even, ?_⟩
  rw [signed_expr_eq_smooth_zero hmrange]
  exact hgood

end
end MixedCircle
