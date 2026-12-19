import MajorArcPairBudget
namespace MixedCircle
noncomputable section
 theorem signed_of_model_error_and_pair_mass {n : ℕ}
    (hn : n ∈ Finset.Icc L C) {model α ε P : ℝ}
    (hmodel : model ≤ α * (H : ℝ))
    (herr : |coeff (arcs 105) n - model| < ε * (H : ℝ))
    (hsum : α + ε ≤ (73 / 100 : ℝ))
    (hpair : P ≤ ((pairs n).card : ℝ))
    (hpay : (48 / 100 : ℝ) * (H : ℝ) < (1737.08 : ℝ) * P) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n +
      coeff (unit \ arcs 1050) n := by
  have hH : (0 : ℝ) < H := by norm_num [H]
  have herr' := (abs_lt.mp herr).2
  have hbudget : (α + ε) * (H : ℝ) ≤ (73 / 100 : ℝ) * (H : ℝ) :=
    mul_le_mul_of_nonneg_right hsum hH.le
  have hmajor : coeff (arcs 105) n < (73 / 100 : ℝ) * (H : ℝ) := by
    calc
      coeff (arcs 105) n < model + ε * (H : ℝ) := by linarith
      _ ≤ α * (H : ℝ) + ε * (H : ℝ) := by linarith
      _ = (α + ε) * (H : ℝ) := by ring
      _ ≤ (73 / 100 : ℝ) * (H : ℝ) := hbudget
  apply signed_of_joint_budget hn
    (A := (73 / 100 : ℝ) * (H : ℝ)) (P := P) hmajor hpair
  norm_num [H] at hpay ⊢
  exact hpay
 theorem signed_of_model725_error005_pairmass {n : ℕ}
    (hn : n ∈ Finset.Icc L C) {model P : ℝ}
    (hmodel : model ≤ (29 / 40 : ℝ) * (H : ℝ))
    (herr : |coeff (arcs 105) n - model| < (1 / 200 : ℝ) * (H : ℝ))
    (hpair : P ≤ ((pairs n).card : ℝ))
    (hpay : (48 / 100 : ℝ) * (H : ℝ) < (1737.08 : ℝ) * P) :
    -(H : ℝ) / 4 < coeff (arcs 1050 \ arcs 105) n +
      coeff (unit \ arcs 1050) n := by
  apply signed_of_model_error_and_pair_mass hn hmodel herr (by norm_num) hpair hpay
end
end MixedCircle
