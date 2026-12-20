import BoxAverage

open Finset
namespace MixedCircle

/-!
The box argument controls an average of shifted coefficients and gives a
uniform upper bound for each coefficient.  This certificate shows that those
two pieces of information alone do not force the coefficient at the centre
of the block to be above `-H/4`.
-/

theorem average_bound_does_not_force_center :
    ∃ f : ℕ → ℝ,
      (∀ j < width, f j ≤ 40 * (H : ℝ)) ∧
      (-(18 / 1000 : ℝ) * (H : ℝ) ≤
        (∑ j ∈ range width, f j) / (width : ℝ)) ∧
      ¬ (-(H : ℝ) / 4 < f 0) := by
  let f : ℕ → ℝ := fun j => if j = 0 then -40 * (H : ℝ) else 0
  refine ⟨f, ?_, ?_, ?_⟩
  · intro j hj
    simp only [f]
    split <;> norm_num [H]
  · have hw : (0 : ℝ) < (width : ℝ) := by norm_num [width]
    have hsum : (∑ j ∈ range width, f j) = -40 * (H : ℝ) := by
      rw [show f = (fun j : ℕ => if j = 0 then -40 * (H : ℝ) else 0) by rfl]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b hb hne
        simp [hne]
      · intro hzero
        exact False.elim (by simpa [width] using hzero)
    rw [hsum]
    norm_num [H, width]
  · intro h
    have h0 := h
    simp [f] at h0
    norm_num [H] at h0

#print axioms MixedCircle.average_bound_does_not_force_center
end MixedCircle
