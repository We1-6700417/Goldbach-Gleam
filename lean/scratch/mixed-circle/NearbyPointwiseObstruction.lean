import BoxAverage
open MeasureTheory Finset
namespace MixedCircle
noncomputable section

def nearOne (i j : Fin 3) : Prop :=
  i.1 ≤ j.1 + 1 ∧ j.1 ≤ i.1 + 1

/-- Existence of a good point at distance at most one from each index does not
force the value at the index itself to be good.  This finite model isolates
the logical gap left by the nearby-good box certificate. -/
theorem nearby_good_not_pointwise :
    ∃ f : Fin 3 → ℝ,
      (∀ i, ∃ j, nearOne i j ∧ -(H : ℝ) / 4 < f j) ∧
      f 1 ≤ -(H : ℝ) / 4 := by
  let f : Fin 3 → ℝ := fun i => if i = 1 then -(H : ℝ) else (H : ℝ)
  refine ⟨f, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨0, ?_, ?_⟩
      · constructor <;> norm_num
      · dsimp [f]
        norm_num [H]
    · refine ⟨0, ?_, ?_⟩
      · constructor <;> norm_num
      · dsimp [f]
        norm_num [H]
    · refine ⟨2, ?_, ?_⟩
      · constructor <;> norm_num
      · dsimp [f]
        norm_num [H]
  · dsimp [f]
    norm_num [H]

end
end MixedCircle
