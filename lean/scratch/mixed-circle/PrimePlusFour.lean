import MixedOrthogonality
import Mathlib.Data.Nat.Factors

open Finset Real
namespace MixedCircle.PrimePlusFour
noncomputable section

def charge : List ℕ → ℝ
  | [] => 0
  | p :: ps => max 0 (17 * log 2 - log p) + charge ps

theorem charge_nonneg (ps : List ℕ) : 0 ≤ charge ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih => exact add_nonneg (le_max_left _ _) ih

theorem charge_lower (ps : List ℕ) (h : ps.prod ≠ 0) :
    ps.length * (17 * log 2) - log ps.prod ≤ charge ps := by
  induction ps with
  | nil => simp [charge]
  | cons p ps ih =>
    rw [List.prod_cons] at h
    obtain ⟨hp, hps⟩ := mul_ne_zero_iff.mp h
    rw [charge, List.prod_cons, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr hp) (Nat.cast_ne_zero.mpr hps),
      List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih hps, le_max_right (0 : ℝ) (17 * log 2 - log p)]

def pay (q : ℕ) : ℝ := 1 - charge q.primeFactorsList / (23 * log 2)

theorem pay_le_one (q : ℕ) : pay q ≤ 1 :=
  sub_le_self _ (div_nonneg (charge_nonneg _) (by positivity))

theorem pay_nonpos {q : ℕ} (hq : q ∈ J) (hf : 5 ≤ q.primeFactorsList.length) :
    pay q ≤ 0 := by
  have hp : 0 < q := lt_of_lt_of_le (by unfold L H; decide : 0 < L-H) (mem_Icc.mp hq).1
  have hu : q ≤ 2^62 := (mem_Icc.mp hq).2.trans (by unfold C H; decide)
  have hprod := Nat.prod_primeFactorsList hp.ne'
  have low := charge_lower q.primeFactorsList (hprod.symm ▸ hp.ne' : q.primeFactorsList.prod ≠ 0)
  rw [hprod] at low
  have high := Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hu : (q : ℝ) ≤ ↑(2^62 : ℕ))
  rw [Nat.cast_pow, Real.log_pow] at high
  norm_num at high
  have ha : (5 : ℝ) ≤ q.primeFactorsList.length := by exact_mod_cast hf
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold pay
  apply sub_nonpos.mpr
  apply (le_div_iff₀ (by positivity : 0 < 23 * Real.log 2)).mpr
  linarith only [mul_le_mul_of_nonneg_right ha hpos.le, low, high]

def good (n : ℕ) (T : Finset ℕ) : Finset ℕ :=
  T.filter fun x => (n-x).primeFactorsList.length ≤ 4

theorem theta_bound {n : ℕ} (hn : n ∈ Icc L C) {T : Finset ℕ}
    (ht : T ⊆ I.filter Nat.Prime) :
    ∑ x ∈ T, log x * pay (n-x) ≤ ∑ x ∈ good n T, log x := by
  rw [good, sum_filter]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hi,hp⟩ := mem_filter.mp (ht hx)
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hp.one_lt.le)
  split
  · exact mul_le_of_le_one_right hl (pay_le_one _)
  · rename_i h
    exact mul_nonpos_of_nonneg_of_nonpos hl (pay_nonpos (reflection hn hi).2 (by omega))

private theorem log_J {q : ℕ} (hq : q ∈ J) : 42 ≤ log q := by
  have hpow : Real.exp 42 < 2746994889972252672 := by
    rw [show (42 : ℝ) = (42 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 42)
      (by norm_num)
  have h : (2746994889972252672 : ℝ) ≤ q := by
    norm_cast
    exact (mem_Icc.mp hq).1
  exact (Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < q)).mpr (hpow.le.trans h)

theorem weighted_mass {n : ℕ} (hn : n ∈ Icc L C) {T : Finset ℕ}
    (ht : T ⊆ I.filter Nat.Prime) :
    42 * (∑ x ∈ T, log x * pay (n-x)) ≤
      ∑ x ∈ good n T, Real.log x * Real.log (n-x : ℕ) := by
  refine le_trans (mul_le_mul_of_nonneg_left (theta_bound hn ht) (by norm_num : (0:ℝ) ≤ 42)) ?_
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hi,hp⟩ := mem_filter.mp (ht (mem_filter.mp hx).1)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (log_J (reflection hn hi).2)
    (Real.log_nonneg (Nat.one_le_cast.mpr hp.one_lt.le))

#print axioms theta_bound
#print axioms weighted_mass
end
end MixedCircle.PrimePlusFour
