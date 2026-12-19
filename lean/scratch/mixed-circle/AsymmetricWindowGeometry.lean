import MixedOrthogonality

namespace MixedCircle

theorem prescribed_pair_asymmetric
    {n p : ℕ} (hn : n ∈ Finset.Icc L C) (hp : p ∈ I) :
    3 * p < n ∧ 2 * n < 3 * (n - p) := by
  have hnL : L ≤ n := (Finset.mem_Icc.mp hn).1
  have hpH : p ≤ H := (Finset.mem_Ioc.mp hp).2
  have h3 : 3 * H < L := by norm_num [H, L]
  have hnp : 3 * p < n := by
    by_contra h
    have hle : n ≤ 3 * p := Nat.le_of_not_gt h
    have : n ≤ 3 * H := hle.trans (Nat.mul_le_mul_left 3 hpH)
    omega
  constructor
  · exact hnp
  · omega

end MixedCircle
