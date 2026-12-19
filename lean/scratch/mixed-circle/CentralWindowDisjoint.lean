import MixedOrthogonality

namespace MixedCircle

/-- For targets in the prescribed range, the central Goldbach strip lies strictly
above the first window I.  Thus a central-third theorem gives no witness in I. -/
theorem central_lower_exceeds_I
    {n p : ℕ} (hn : n ∈ Finset.Icc L C) (hp : p ∈ I) :
    ¬ n ≤ 3 * p := by
  have hnL : L ≤ n := (Finset.mem_Icc.mp hn).1
  have hpH : p ≤ H := (Finset.mem_Ioc.mp hp).2
  have h3 : 3 * H < L := by norm_num [H, L]
  intro hnp
  have hnp' : n ≤ 3 * H := hnp.trans (Nat.mul_le_mul_left 3 hpH)
  exact (not_le_of_gt h3) (hnL.trans hnp')

/-- No p in I satisfies the central condition n ≤ 3p ≤ 2n. -/
theorem no_central_witness_in_I
    {n p : ℕ} (hn : n ∈ Finset.Icc L C) (hp : p ∈ I) :
    ¬ (n ≤ 3 * p ∧ 3 * p ≤ 2 * n) := by
  intro h
  exact central_lower_exceeds_I hn hp h.1

end MixedCircle
