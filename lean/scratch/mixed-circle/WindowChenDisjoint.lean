import Mathlib

namespace MixedCircle

def H : ℕ := 10^18
def L : ℕ := 13 * 2^58

theorem three_mul_H_lt_L : 3 * H < L := by
  norm_num [H, L]

theorem seven_mul_H_lt_two_L : 7 * H < 2 * L := by
  norm_num [H, L]

theorem roughFifth_left_disjoint {n p : ℕ}
    (hn : L ≤ n) (hpI : p ≤ H) (hrough : n < 3 * p) : False := by
  have hnp : n < 3 * H := lt_of_lt_of_le hrough (Nat.mul_le_mul_left 3 hpI)
  exact (Nat.not_lt_of_ge hn) (lt_trans hnp three_mul_H_lt_L)

def boxTargets (N : ℕ) : Finset ℕ := Finset.Icc ((5*N+3)/4) (7*N/4)
def inWindow (N p : ℕ) : Prop := N < 2*p ∧ p ≤ N

theorem chen_box_left_disjoint {m N p : ℕ}
    (hm : m ∈ boxTargets N) (hmL : L ≤ m) (hp : inWindow N p)
    (hpI : p ≤ H) : False := by
  have hmupper : m ≤ 7*N/4 := (Finset.mem_Icc.mp hm).2
  have hNlower : 4*m ≤ 7*N := by
    omega
  have hNL : 4*L ≤ 7*N := le_trans (Nat.mul_le_mul_left 4 hmL) hNlower
  have h14H : 14*H < 4*L := by nlinarith [seven_mul_H_lt_two_L]
  have h14N : 14*H < 7*N := lt_of_lt_of_le h14H hNL
  have hN2H : 2*H < N := by nlinarith
  have hpLower : N < 2*p := hp.1
  have hpUpper : 2*p ≤ 2*H := Nat.mul_le_mul_left 2 hpI
  have : N < 2*H := lt_of_lt_of_le hpLower hpUpper
  exact (Nat.not_lt_of_ge (Nat.le_of_lt hN2H)) this

end MixedCircle

