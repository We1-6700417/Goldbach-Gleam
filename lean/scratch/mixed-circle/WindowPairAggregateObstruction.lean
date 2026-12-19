import Mathlib

namespace MixedCircle

/-!
The aggregate lower bound in `WindowPairAggregate` is compatible with one
target having no window pair.  This small certificate isolates the logical
gap: a total count and a uniform upper bound do not imply a pointwise positive
count.
-/

theorem aggregate_count_does_not_force_pointwise :
    ∃ f : ℕ → ℕ,
      (∀ n < 126502555013873665, f n ≤ 27000000000000000) ∧
      396000000000000 * 183000000000000 ≤
        ∑ n in Finset.range 126502555013873665, f n ∧
      ¬ (∀ n < 126502555013873665, 0 < f n) := by
  let N : ℕ := 126502555013873665
  let K : ℕ := 27000000000000000
  let f : ℕ → ℕ := fun n => if n = 0 then 0 else K
  refine ⟨f, ?_, ?_, ?_⟩
  · intro n hn
    simp only [f]
    split <;> omega
  · have hsum : (∑ n in Finset.range N, f n) = (N - 1) * K := by
      rw [show N = 126502555013873665 by rfl]
      simp only [f]
      rw [Finset.sum_eq_sum_range_succ_comm]
      -- The summand is zero at the first index and constant afterwards.
      simp [Finset.sum_range_succ, Nat.zero_add, Nat.add_zero]
      omega
    rw [show N = 126502555013873665 by rfl] at hsum ⊢
    rw [hsum]
    norm_num
  · intro h
    have h0 := h 0 (by norm_num)
    simp [f] at h0

end MixedCircle

#print axioms MixedCircle.aggregate_count_does_not_force_pointwise
