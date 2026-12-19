import MixedOrthogonality
import Mathlib.Data.Nat.Factors

open Finset Real
namespace MixedCircle.PrimePlusThree
noncomputable section

-- b = 8 log₂ Y. Both 164 and 184 are used in the estimates.
def charge (b : ℕ) : List ℕ → ℝ
  | [] => 0
  | p :: ps => max 0 (b * log 2 - 8 * log p) + charge b ps

theorem charge_nonneg (b : ℕ) (ps : List ℕ) : 0 ≤ charge b ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih => exact add_nonneg (le_max_left _ _) ih

theorem charge_lower (b : ℕ) (ps : List ℕ) (h : ps.prod ≠ 0) :
    ps.length * (b * log 2) - 8 * log ps.prod ≤ charge b ps := by
  induction ps with
  | nil => simp [charge]
  | cons p ps ih =>
    rw [List.prod_cons] at h
    obtain ⟨hp, hps⟩ := mul_ne_zero_iff.mp h
    rw [charge, List.prod_cons, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr hp) (Nat.cast_ne_zero.mpr hps),
      List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih hps, le_max_right (0 : ℝ) (b * log 2 - 8 * log p)]

def pay (b q : ℕ) : ℝ := 1 - charge b q.primeFactorsList / ((4*(b:ℝ)-493) * log 2)

private theorem denom_pos {b : ℕ} (hb : 124 ≤ b) : 0 < (4*(b:ℝ)-493) * log 2 := by
  have hb' : (124:ℝ) ≤ b := by exact_mod_cast hb
  exact mul_pos (by linarith) (Real.log_pos (by norm_num))

theorem pay_le_one {b : ℕ} (hb : 124 ≤ b) (q : ℕ) : pay b q ≤ 1 :=
  sub_le_self _ (div_nonneg (charge_nonneg _ _) (denom_pos hb).le)

set_option exponentiation.threshold 512 in
theorem pay_nonpos {b q : ℕ} (hb : 124 ≤ b) (hq : q ∈ J) (hf : 4 ≤ q.primeFactorsList.length) :
    pay b q ≤ 0 := by
  have hp : 0 < q := lt_of_lt_of_le (by unfold L H; decide : 0 < L-H) (mem_Icc.mp hq).1
  have hu : q^8 ≤ 2^493 :=
    (Nat.pow_le_pow_left (mem_Icc.mp hq).2 8).trans (by unfold C H; decide)
  have hprod := Nat.prod_primeFactorsList hp.ne'
  have low := charge_lower b q.primeFactorsList (hprod.symm ▸ hp.ne' : q.primeFactorsList.prod ≠ 0)
  rw [hprod] at low
  have high := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hp 8))
    (Nat.cast_le.mpr hu : ((q^8:ℕ) : ℝ) ≤ ↑(2^493 : ℕ))
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow] at high
  norm_num at high
  have ha : (4 : ℝ) ≤ q.primeFactorsList.length := by exact_mod_cast hf
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold pay
  apply sub_nonpos.mpr
  apply (le_div_iff₀ (denom_pos hb)).mpr
  linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg (Nat.cast_nonneg b) hpos.le), low, high]

def good (n : ℕ) (T : Finset ℕ) : Finset ℕ :=
  T.filter fun x => (n-x).primeFactorsList.length ≤ 3

theorem smooth_count {b n : ℕ} (hb : 124 ≤ b) (hn : n ∈ Icc L C) {T : Finset ℕ}
    (ht : T ⊆ I.filter Nat.Prime) (w : ℕ → ℝ) (hw : ∀ x ∈ T, w x ∈ Set.Icc (0:ℝ) 42) :
    ∑ x ∈ T, w x * pay b (n-x) ≤ 42 * (good n T).card := by
  have hsum : 42 * ((good n T).card : ℝ) = ∑ _x ∈ good n T, (42 : ℝ) := by simp [mul_comm]
  rw [hsum, good, sum_filter]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hi,_⟩ := mem_filter.mp (ht hx)
  obtain ⟨hlo,hhi⟩ := hw x hx
  split
  · exact (mul_le_of_le_one_right hlo (pay_le_one hb _)).trans hhi
  · rename_i h
    exact mul_nonpos_of_nonneg_of_nonpos hlo (pay_nonpos hb (reflection hn hi).2 (by omega))

theorem three_factor_floor {n : ℕ} (hn : n ∈ Icc L C) {T : Finset ℕ}
    (ht : T ⊆ I.filter Nat.Prime) (w : ℕ → ℝ) (hw : ∀ x ∈ T, w x ∈ Set.Icc (0:ℝ) 42)
    (hs : 42 * (23480868456243 : ℝ) < ∑ x ∈ T, w x * pay 164 (n-x)) :
    23480868456244 ≤ (good n T).card := by
  have h := hs.trans_le (smooth_count (by decide : 124 ≤ 164) hn ht w hw)
  have hc : (23480868456243 : ℝ) < (good n T).card :=
    lt_of_mul_lt_mul_left h (by norm_num)
  exact Nat.succ_le_of_lt (by exact_mod_cast hc)

theorem improved_floor {n : ℕ} (hn : n ∈ Icc L C) {T : Finset ℕ}
    (ht : T ⊆ I.filter Nat.Prime) (w : ℕ → ℝ) (hw : ∀ x ∈ T, w x ∈ Set.Icc (0:ℝ) 42)
    (hs : 42 * (123796123563653 : ℝ) < ∑ x ∈ T, w x * pay 184 (n-x)) :
    123796123563654 ≤ (good n T).card := by
  have h := hs.trans_le (smooth_count (by decide : 124 ≤ 184) hn ht w hw)
  have hc : (123796123563653 : ℝ) < (good n T).card :=
    lt_of_mul_lt_mul_left h (by norm_num)
  exact Nat.succ_le_of_lt (by exact_mod_cast hc)

/-- The single-prime debit exhausts the estimate for every admissible cutoff
    once the two prefix bounds are supplied. -/
theorem debit_exhausts {x A B r cost : ℝ}
    (h : 493 < 24*x) (ha : 3*r ≤ A) (hb : 24*B ≤ 493*A)
    (hc : A*x-B ≤ (3*x-493/8)*cost) : r ≤ cost := by
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 3*x-493/8)
  linarith only [mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ x-493/24), hb, hc]

#print axioms improved_floor
#print axioms debit_exhausts
#print axioms pay_nonpos
#print axioms three_factor_floor
end
end MixedCircle.PrimePlusThree
