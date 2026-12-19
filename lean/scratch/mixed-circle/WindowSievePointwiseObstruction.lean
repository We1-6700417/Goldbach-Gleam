import Mathlib
namespace MixedCircle
 theorem no_positive_pointwise_prime_pair_floor {c : ℝ} (hc : 0 < c) :
    ¬ (∀ m : ℕ,
      (if Nat.Prime (10 - m) ∧ Nat.Prime (10 + m) then (1 : ℝ) else 0) ≥ c) := by
  intro h
  have hm := h 1
  norm_num at hm
  linarith
 theorem no_positive_floor_on_interval {N M : ℕ} {c : ℝ}
    (hc : 0 < c)
    (hbad : ¬ (Nat.Prime (N - M) ∧ Nat.Prime (N + M))) :
    ¬ (∀ m : ℕ, m ≤ M →
      (if Nat.Prime (N - m) ∧ Nat.Prime (N + m) then (1 : ℝ) else 0) ≥ c) := by
  intro h
  have hh := h M (le_refl M)
  rw [ite_eq_right hbad] at hh
  linarith
end MixedCircle
