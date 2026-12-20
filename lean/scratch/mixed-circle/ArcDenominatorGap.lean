import MixedOrthogonality

namespace MixedCircle

/-!
The large-denominator minor-arc theorem uses rational centres with denominators
above 1050.  Such centres are outside the frozen `arcs 1050` set.  The point
`1/1051` is a concrete certificate of this mismatch.
-/

theorem rational_1051_mem_unit_not_mem_arcs1050 :
    (1 / (1051 : ℝ)) ∈ unit ∧ (1 / (1051 : ℝ)) ∉ arcs 1050 := by
  constructor
  · norm_num [unit]
  · intro h
    obtain ⟨hu, d, hd, a, ha, hcop, hnear⟩ := h
    obtain ⟨hd1, hd1050⟩ := Finset.mem_Icc.mp hd
    obtain ⟨ha0, had⟩ := Finset.mem_Icc.mp ha
    have hdp : (0 : ℝ) < d := by exact_mod_cast hd1
    have hden : (0 : ℝ) < (1051 : ℝ) * d := by positivity
    let z : ℤ := (d : ℤ) - 1051 * (a : ℤ)
    have hz : z ≠ 0 := by
      intro hz0
      dsimp [z] at hz0
      omega
    have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
      have hi : (1 : ℤ) ≤ |z| := Int.one_le_abs hz
      exact_mod_cast hi
    have hform : (1 : ℝ) / 1051 - (a : ℝ) / d =
        ((z : ℝ) / ((1051 : ℝ) * d)) := by
      dsimp [z]
      push_cast
      field_simp
    have hlow : (1 : ℝ) / ((1051 : ℝ) * d) ≤
        |(1 : ℝ) / 1051 - (a : ℝ) / d| := by
      rw [hform, abs_div, abs_of_pos hden]
      exact (div_le_div_iff_of_pos_right hden).mpr hz1
    have hsmall : |(1 : ℝ) / 1051 - (a : ℝ) / d| ≤
        (1050 : ℝ) / ((d : ℝ) * H) := hnear
    have hden' : (d : ℝ) * H = (H : ℝ) * d := by ring
    rw [hden'] at hsmall
    have hcontra : (1050 : ℝ) / ((d : ℝ) * H) <
        (1 : ℝ) / ((1051 : ℝ) * d) := by
      have hdpos : (0 : ℝ) < d := hdp
      have hHpos : (0 : ℝ) < (H : ℝ) := by norm_num [H]
      field_simp
      norm_num [H]
    linarith

#print axioms MixedCircle.rational_1051_mem_unit_not_mem_arcs1050
end MixedCircle
