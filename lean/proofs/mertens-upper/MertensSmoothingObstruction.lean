import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace MertensSmoothingObstruction

/-- The cost of positive shifts can pay for adaptation of every coefficient in a finite
head and tail. This bounds from below an estimate that treats the tail by absolute values. -/
theorem absolute_tail_lower {ι : Type*} (head tail : Finset ι)
    (old smoothed phase : ι → ℂ) {b root : ℝ}
    (hb : 0 ≤ b) (hroot : 2 * ((head.card : ℝ) + tail.card) ≤ root)
    (hphase : ∀ i ∈ head, ‖phase i‖ ≤ 1)
    (hhead : ∀ i ∈ head, ‖smoothed i - old i‖ ≤ b)
    (htail : ∀ i ∈ tail, ‖smoothed i - old i‖ ≤ b) :
    -2 * (∑ i ∈ head, (phase i * old i).re) + 2 * (∑ i ∈ tail, ‖old i‖) ≤
      root * b - 2 * (∑ i ∈ head, (phase i * smoothed i).re) +
        2 * (∑ i ∈ tail, ‖smoothed i‖) := by
  have headSum : (∑ i ∈ head, (phase i * smoothed i).re) ≤
      (∑ i ∈ head, (phase i * old i).re) + (head.card : ℝ) * b := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have bound := calc
      (phase i * (smoothed i - old i)).re ≤ ‖phase i * (smoothed i - old i)‖ :=
        Complex.re_le_norm _
      _ = ‖phase i‖ * ‖smoothed i - old i‖ := Complex.norm_mul _ _
      _ ≤ ‖smoothed i - old i‖ := mul_le_of_le_one_left (norm_nonneg _) (hphase i hi)
      _ ≤ b := hhead i hi
    rw [mul_sub, Complex.sub_re] at bound
    linarith only [bound]
  have tailSum : (∑ i ∈ tail, ‖old i‖) ≤
      (∑ i ∈ tail, ‖smoothed i‖) + (tail.card : ℝ) * b := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    calc
      ‖old i‖ = ‖smoothed i - (smoothed i - old i)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖smoothed i‖ + ‖smoothed i - old i‖ := norm_sub_le _ _
      _ ≤ ‖smoothed i‖ + b := add_le_add_right (htail i hi) _
  have cost := mul_le_mul_of_nonneg_right hroot hb
  linarith only [headSum, tailSum, cost]

end MertensSmoothingObstruction
