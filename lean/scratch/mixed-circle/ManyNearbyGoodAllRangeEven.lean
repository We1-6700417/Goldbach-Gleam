import NearbyGood
open MeasureTheory Finset
namespace MixedCircle
noncomputable section

private theorem gap_le_range_many : 16 * (width - 1) ≤ C - L := by
  norm_num [width, C, L]

set_option maxRecDepth 12000 in
theorem many_nearby_good_all_range_even {n : ℕ}
    (hn : n ∈ Finset.Icc L C) (he : Even n) :
    ∃ b s : ℕ, ∃ T : Finset ℕ,
      s ≤ 7 * (width - 1) ∧
      29600000000000 ≤ T.card ∧
      ∀ j ∈ T,
        b + 2*s + 2*j ∈ Finset.Icc L C ∧
        Even (b + 2*s + 2*j) ∧
        b + 2*s + 2*j ≤ n + 16 * (width - 1) ∧
        n ≤ b + 2*s + 2*j + 16 * (width - 1) ∧
        -(H : ℝ) / 4 <
          coeff (arcs 1050 \ arcs 105) (b + 2*s + 2*j) +
            coeff (unit \ arcs 1050) (b + 2*s + 2*j) := by
  obtain ⟨hnL, hnC⟩ := Finset.mem_Icc.mp hn
  by_cases hlo : n ≤ C - 16 * (width - 1)
  · obtain ⟨s, hs, hcard⟩ := many_smooth n
    let T := (range width).filter fun j =>
      -(H : ℝ) / 4 < smooth 0 (n + 2*s + 2*j)
    refine ⟨n, s, T, hs, ?_, ?_⟩
    · dsimp [T]
      exact hcard
    · intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hjr := Finset.mem_range.mp hj'.1
      have hshift : 2*s + 2*j ≤ 16 * (width - 1) := by
        have hs' : 2*s ≤ 14 * (width - 1) := by
          calc
            2*s ≤ 2 * (7 * (width - 1)) := Nat.mul_le_mul_left 2 hs
            _ = 14 * (width - 1) := by ring
        have hjle : j ≤ width - 1 := by omega
        have hj' : 2*j ≤ 2 * (width - 1) := Nat.mul_le_mul_left 2 hjle
        omega
      have hmrange : n + 2*s + 2*j ∈ Finset.Icc L C := by
        apply Finset.mem_Icc.mpr
        constructor
        · omega
        · have hcap : 16 * (width - 1) ≤ C := by norm_num [width, C]
          have hupper : n + 16 * (width - 1) ≤ C :=
            (Nat.le_sub_iff_add_le hcap).mp hlo
          omega
      have hm_even : Even (n + 2*s + 2*j) := by
        have hbase_even : Even (n + 2*s) := Even.add he (even_two_mul s)
        exact Even.add hbase_even (even_two_mul j)
      have hsigned := signed_expr_eq_smooth_zero hmrange
      refine ⟨hmrange, hm_even, ?_, ?_, ?_⟩
      · omega
      · omega
      · rw [hsigned]
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hj'.2
  · let b := C - 16 * (width - 1)
    have hb_range : b ∈ Finset.Icc L (C - 16 * (width - 1)) := by
      dsimp [b]
      apply Finset.mem_Icc.mpr
      constructor
      · norm_num [width, C, L]
      · rfl
    have hb_even : Even b := by
      refine ⟨1880000000000000008, ?_⟩
      dsimp [b]
      norm_num [C, width]
    obtain ⟨s, hs, hcard⟩ := many_smooth b
    let T := (range width).filter fun j =>
      -(H : ℝ) / 4 < smooth 0 (b + 2*s + 2*j)
    refine ⟨b, s, T, hs, ?_, ?_⟩
    · dsimp [T]
      exact hcard
    · intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hjr := Finset.mem_range.mp hj'.1
      have hshift : 2*s + 2*j ≤ 16 * (width - 1) := by
        have hs' : 2*s ≤ 14 * (width - 1) := by
          calc
            2*s ≤ 2 * (7 * (width - 1)) := Nat.mul_le_mul_left 2 hs
            _ = 14 * (width - 1) := by ring
        have hjle : j ≤ width - 1 := by omega
        have hj' : 2*j ≤ 2 * (width - 1) := Nat.mul_le_mul_left 2 hjle
        omega
      have hmrange : b + 2*s + 2*j ∈ Finset.Icc L C := by
        apply Finset.mem_Icc.mpr
        constructor
        · have := (Finset.mem_Icc.mp hb_range).1
          omega
        · have hcap : 16 * (width - 1) ≤ C := by norm_num [width, C]
          have hupper : b + 16 * (width - 1) ≤ C := by
            dsimp [b]
            exact (Nat.le_sub_iff_add_le hcap).mp (Nat.le_refl _)
          omega
      have hm_even : Even (b + 2*s + 2*j) := by
        have hbase_even : Even (b + 2*s) := Even.add hb_even (even_two_mul s)
        exact Even.add hbase_even (even_two_mul j)
      have hsigned := signed_expr_eq_smooth_zero hmrange
      refine ⟨hmrange, hm_even, ?_, ?_, ?_⟩
      · have hnbase : b ≤ n := by
          dsimp [b]
          omega
        have hmC : b + 2*s + 2*j ≤ C := (Finset.mem_Icc.mp hmrange).2
        omega
      · have hnbase : b ≤ n := by
          dsimp [b]
          omega
        have hmlo : b ≤ b + 2*s + 2*j := by omega
        dsimp [b]
        omega
      · rw [hsigned]
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hj'.2

end
end MixedCircle
