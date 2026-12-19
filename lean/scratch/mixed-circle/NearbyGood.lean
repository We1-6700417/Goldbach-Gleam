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

theorem signed_expr_eq_smooth_zero {n : ℕ}
    (hn : n ∈ Finset.Icc L C) :
    coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n =
      smooth 0 n := by
  have h1 := coeff_sdiff unit (arcs 1050) n (arcs_measurable 1050)
    (arcs_sub 1050) (Set.Subset.refl _)
  have h2 := coeff_sdiff (arcs 1050) (arcs 105) n (arcs_measurable 105)
    (arcs_mono (by decide : 105 ≤ 1050)) (arcs_sub 1050)
  have h3 := coeff_sdiff unit (arcs 105) n (arcs_measurable 105)
    (arcs_sub 105) (Set.Subset.refl _)
  have hsmooth : smooth 0 n = coeff (unit \ arcs 105) n := by
    simp only [smooth, coeff, outside, pow_zero, mul_one]
  rw [hsmooth]
  calc
    coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n =
        (coeff (arcs 1050) n - coeff (arcs 105) n) +
          (coeff unit n - coeff (arcs 1050) n) := by rw [h1, h2]
    _ = coeff unit n - coeff (arcs 105) n := by ring
    _ = coeff (unit \ arcs 105) n := h3.symm

theorem nearby_good_even_in_range {n : ℕ}
    (hn : n ∈ Finset.Icc L (C - 16 * (width - 1))) (he : Even n) :
    ∃ m : ℕ, m ∈ Finset.Icc L C ∧ Even m ∧
      -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) m +
        coeff (unit \ arcs 1050) m := by
  obtain ⟨q, hq, hgood⟩ := nearby_good n
  have hq2 : 2*q ≤ 16 * (width - 1) := by nlinarith
  obtain ⟨hnL, hnU⟩ := Finset.mem_Icc.mp hn
  have hm : n + 2*q ∈ Finset.Icc L C := by
    apply Finset.mem_Icc.mpr
    constructor
    · omega
    · have hgap : 16 * (width - 1) ≤ C - L := by
        norm_num [width, C, L]
      omega
  refine ⟨n + 2*q, hm, ?_, ?_⟩
  · rcases he with ⟨k, hk⟩
    refine ⟨k + q, ?_⟩
    omega
  · have hrewrite : n + 2*q = n + 2*q := rfl
    rw [hrewrite, signed_expr_eq_smooth_zero hm]
    exact hgood

end
end MixedCircle
