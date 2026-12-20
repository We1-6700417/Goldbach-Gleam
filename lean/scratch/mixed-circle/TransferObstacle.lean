import Mathlib
import BoxAverage
open MeasureTheory Finset
namespace MixedCircle
noncomputable section

def witness_bad (j : ℕ) : ℝ := if j = 0 then -(H : ℝ) / 4 else 0

theorem witness_bad_upper : ∀ j, witness_bad j ≤ 117 * (H : ℝ) := by
  intro j
  unfold witness_bad
  split <;> norm_num [H]

theorem witness_bad_average :
    -(18/1000 : ℝ) * (H : ℝ) ≤
      (∑ j ∈ range width, witness_bad j) / (width : ℝ) := by
  have hw : (0 : ℕ) ∈ range width := by
    apply mem_range.mpr
    norm_num [width]
  have hs : (∑ j ∈ range width, witness_bad j) = -(H : ℝ) / 4 := by
    simp only [witness_bad]
    rw [sum_eq_single 0]
    · simp
    · intro b hb hb0
      simp [hb0]
    · intro h0
      exact False.elim (h0 hw)
  rw [hs]
  norm_num [H, width]

theorem witness_bad_not_pointwise :
    ¬ (∀ j ∈ range width, -(H : ℝ) / 4 < witness_bad j) := by
  intro h
  have h0 := h 0 (by norm_num [width])
  simp [witness_bad] at h0

theorem average_bound_no_pointwise :
    ∃ f : ℕ → ℝ,
      (∀ j, f j ≤ 117 * (H : ℝ)) ∧
      -(18/1000 : ℝ) * (H : ℝ) ≤
        (∑ j ∈ range width, f j) / (width : ℝ) ∧
      ¬ (∀ j ∈ range width, -(H : ℝ) / 4 < f j) := by
  exact ⟨witness_bad, witness_bad_upper, witness_bad_average, witness_bad_not_pointwise⟩

end
end MixedCircle
