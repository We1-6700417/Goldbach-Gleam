import MinorPhaseTightEnergy

namespace MixedCircle
noncomputable section

/-- With the best currently proved absolute-energy bound `40 H`, a transfer
argument based only on a uniform phase bound `rho` can be compatible with the
available upper bound `smooth 0 m <= 40 H` only when `rho < 161/160`.
This is a numerical obstruction to the universal estimate `rho = 2`. -/
theorem phase_transfer_threshold {ρ : ℝ}
    (hρ : (161 / 160 : ℝ) ≤ ρ) :
    ¬ (-(H : ℝ) / 4 + ρ * (40 * (H : ℝ)) < 40 * (H : ℝ)) := by
  have hH : (0 : ℝ) < H := by norm_num [H]
  have hbase : -(H : ℝ) / 4 + (161 / 160 : ℝ) * (40 * (H : ℝ)) =
      161 / 160 * (40 * (H : ℝ)) - H / 4 := by ring
  have hρmul : (161 / 160 : ℝ) * (40 * (H : ℝ)) ≤ ρ * (40 * (H : ℝ)) := by
    exact mul_le_mul_of_nonneg_right hρ (by positivity)
  have hnum : 40 * (H : ℝ) ≤
      -(H : ℝ) / 4 + (161 / 160 : ℝ) * (40 * (H : ℝ)) := by
    norm_num [H]
  intro h
  have hchain : 40 * (H : ℝ) ≤
      -(H : ℝ) / 4 + ρ * (40 * (H : ℝ)) := by
    exact hnum.trans (by linarith [hρmul])
  exact (not_lt_of_ge hchain) h

/-- The phase-budget theorem obtained from the pointwise estimate
`‖step^q-1‖ ≤ 2` gives `80 H`, which is far above the threshold needed by the
previous obstruction. -/
theorem uniform_phase_budget_exceeds_transfer_threshold (n q : ℕ) :
    (161 / 160 : ℝ) * (40 * (H : ℝ)) <
      2 * (40 * (H : ℝ)) ∧
    (H : ℝ) / 4 < 2 * (40 * (H : ℝ)) := by
  norm_num [H]

#print axioms phase_transfer_threshold
#print axioms uniform_phase_budget_exceeds_transfer_threshold

end
end MixedCircle
