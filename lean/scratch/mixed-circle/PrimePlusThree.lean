import MixedOrthogonality
import Mathlib.Data.Nat.Factors

open Finset Real
namespace MixedCircle.PrimePlusThree
noncomputable section

-- 8 log Y = 164 log 2. Work without fractional log exponents.
def charge : List ℕ → ℝ
  | [] => 0
  | p :: ps => max 0 (164 * log 2 - 8 * log p) + charge ps

theorem charge_nonneg (ps : List ℕ) : 0 ≤ charge ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih => exact add_nonneg (le_max_left _ _) ih

theorem charge_lower (ps : List ℕ) (h : ps.prod ≠ 0) :
    ps.length * (164 * log 2) - 8 * log ps.prod ≤ charge ps := by
  induction ps with
  | nil => simp [charge]
  | cons p ps ih =>
    rw [List.prod_cons] at h
    obtain ⟨hp, hps⟩ := mul_ne_zero_iff.mp h
    rw [charge, List.prod_cons, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr hp) (Nat.cast_ne_zero.mpr hps),
      List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih hps, le_max_right (0 : ℝ) (164 * log 2 - 8 * log p)]

def pay (q : ℕ) : ℝ := 1 - charge q.primeFactorsList / (163 * log 2)

theorem pay_le_one (q : ℕ) : pay q ≤ 1 :=
  sub_le_self _ (div_nonneg (charge_nonneg _) (by positivity))

set_option exponentiation.threshold 512 in
theorem pay_nonpos {q : ℕ} (hq : q ∈ J) (hf : 4 ≤ q.primeFactorsList.length) :
    pay q ≤ 0 := by
  have hp : 0 < q := lt_of_lt_of_le (by unfold L H; decide : 0 < L-H) (mem_Icc.mp hq).1
  have hu : q^8 ≤ 2^493 :=
    (Nat.pow_le_pow_left (mem_Icc.mp hq).2 8).trans (by unfold C H; decide)
  have hprod := Nat.prod_primeFactorsList hp.ne'
  have low := charge_lower q.primeFactorsList (hprod.symm ▸ hp.ne' : q.primeFactorsList.prod ≠ 0)
  rw [hprod] at low
  have high := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hp 8))
    (Nat.cast_le.mpr hu : ((q^8:ℕ) : ℝ) ≤ ↑(2^493 : ℕ))
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow] at high
  norm_num at high
  have ha : (4 : ℝ) ≤ q.primeFactorsList.length := by exact_mod_cast hf
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold pay
  apply sub_nonpos.mpr
  apply (le_div_iff₀ (by positivity : 0 < 163 * Real.log 2)).mpr
  linarith only [mul_le_mul_of_nonneg_right ha hpos.le, low, high]

def good (n : ℕ) (T : Finset ℕ) : Finset ℕ :=
  T.filter fun x => (n-x).primeFactorsList.length ≤ 3

theorem smooth_count {n : ℕ} (hn : n ∈ Icc L C) {T : Finset ℕ}
    (ht : T ⊆ I.filter Nat.Prime) (w : ℕ → ℝ) (hw : ∀ x ∈ T, w x ∈ Set.Icc (0:ℝ) 42) :
    ∑ x ∈ T, w x * pay (n-x) ≤ 42 * (good n T).card := by
  have hsum : 42 * ((good n T).card : ℝ) = ∑ _x ∈ good n T, (42 : ℝ) := by simp [mul_comm]
  rw [hsum, good, sum_filter]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hi,_⟩ := mem_filter.mp (ht hx)
  obtain ⟨hlo,hhi⟩ := hw x hx
  split
  · exact (mul_le_of_le_one_right hlo (pay_le_one _)).trans hhi
  · rename_i h
    exact mul_nonpos_of_nonneg_of_nonpos hlo (pay_nonpos (reflection hn hi).2 (by omega))

theorem three_factor_floor {n : ℕ} (hn : n ∈ Icc L C) {T : Finset ℕ}
    (ht : T ⊆ I.filter Nat.Prime) (w : ℕ → ℝ) (hw : ∀ x ∈ T, w x ∈ Set.Icc (0:ℝ) 42)
    (hs : 42 * (23480868456243 : ℝ) < ∑ x ∈ T, w x * pay (n-x)) :
    23480868456244 ≤ (good n T).card := by
  have h := hs.trans_le (smooth_count hn ht w hw)
  have hc : (23480868456243 : ℝ) < (good n T).card :=
    lt_of_mul_lt_mul_left h (by norm_num)
  exact Nat.succ_le_of_lt (by exact_mod_cast hc)

#print axioms pay_nonpos
#print axioms three_factor_floor
end
end MixedCircle.PrimePlusThree
