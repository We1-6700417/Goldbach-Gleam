import MinorTightCount

open Finset
namespace MixedCircle
noncomputable section

/-!
The tight box certificate gives a large number of good points in a block and
an `80 H` variation bound between translated values.  The following finite
model shows that those two numerical statements still do not force the first
point of the block to be good.  This isolates the remaining pointwise input
without making any claim about the actual Fourier coefficient.
-/

theorem tight_block_count_and_variation_do_not_force_origin :
    ∃ f : ℕ → ℝ,
      90838509316770 ≤
        ((range width).filter fun j => -(H : ℝ) / 4 < f j).card ∧
      (∀ j : ℕ, |f (j + 1) - f j| ≤ 80 * (H : ℝ)) ∧
      f 0 ≤ -(H : ℝ) / 4 := by
  let f : ℕ → ℝ := fun j => if j = 0 then -(H : ℝ) / 4 else (H : ℝ)
  refine ⟨f, ?_, ?_, ?_⟩
  · have heq :
        (range width).filter (fun j => -(H : ℝ) / 4 < f j) =
          (range width).erase 0 := by
      ext j
      simp only [mem_filter, mem_range, mem_erase]
      by_cases hj : j = 0
      · subst j
        simp [f, H]
      · simp [f, hj]
        norm_num [H]
    rw [heq]
    have hcard : ((range width).erase 0).card = width - 1 := by
      have hmem : 0 ∈ range width := by simp [width]
      rw [card_erase_of_mem hmem, card_range]
    rw [hcard]
    norm_num [width]
  · intro j
    by_cases hj : j = 0
    · subst j
      simp only [f, if_pos rfl]
      norm_num [H]
    · have hj1 : j + 1 ≠ 0 := by omega
      simp [f, hj, hj1]
  · simp only [f, if_pos rfl]
    rfl

#print axioms tight_block_count_and_variation_do_not_force_origin

end
end MixedCircle
