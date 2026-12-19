import MixedOrthogonality
import Mathlib.Data.Nat.Factors

open Finset Real
namespace MixedCircle.FourFactors
noncomputable section

-- Count prime factors with multiplicity. The exponent 43 makes the cutoff 2^43.
def fee : List ℕ → ℝ
  | [] => 0
  | p :: ps => max 0 (43 * log 2 - log p) + fee ps

theorem fee_nonneg (ps : List ℕ) : 0 ≤ fee ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih => exact add_nonneg (le_max_left _ _) ih

theorem fee_lower (ps : List ℕ) (h : ps.prod ≠ 0) :
    ps.length * (43 * log 2) - log ps.prod ≤ fee ps := by
  induction ps with
  | nil => simp [fee]
  | cons p ps ih =>
    rw [List.prod_cons] at h
    obtain ⟨hp, hps⟩ := mul_ne_zero_iff.mp h
    rw [fee, List.prod_cons, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr hp) (Nat.cast_ne_zero.mpr hps),
      List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih hps, le_max_right (0 : ℝ) (43 * log 2 - log p)]

def pay (m : ℕ) : ℝ := 1 - fee m.primeFactorsList / (93 * log 2)

theorem pay_le_one (m : ℕ) : pay m ≤ 1 := by
  exact sub_le_self _ (div_nonneg (fee_nonneg _) (by positivity))

theorem pay_nonpos {m : ℕ} (hm : 0 < m) (hu : m ≤ 2^122)
    (hf : 5 ≤ m.primeFactorsList.length) : pay m ≤ 0 := by
  have hprod := Nat.prod_primeFactorsList hm.ne'
  have low := fee_lower m.primeFactorsList (hprod.symm ▸ hm.ne' : m.primeFactorsList.prod ≠ 0)
  rw [hprod] at low
  have high := Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hu : (m : ℝ) ≤ ↑(2^122 : ℕ))
  rw [Nat.cast_pow, Real.log_pow] at high
  norm_num at high
  have ha : (5 : ℝ) ≤ m.primeFactorsList.length := by exact_mod_cast hf
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold pay
  apply sub_nonpos.mpr
  apply (le_div_iff₀ (by positivity : 0 < 93 * Real.log 2)).mpr
  linarith only [mul_le_mul_of_nonneg_right ha hpos.le, low, high]

theorem window_product {n x : ℕ} (hn : n ∈ Icc L C) (hi : x ∈ I) :
    0 < x * (n-x) ∧ x * (n-x) ≤ 2^122 := by
  have hx := mem_Ioc.mp hi
  have hj := mem_Icc.mp (reflection hn hi).2
  constructor
  · exact Nat.mul_pos (lt_trans (by unfold H; decide : 0 < H/2) hx.1)
      (lt_of_lt_of_le (by unfold L H; decide : 0 < L-H) hj.1)
  · exact (Nat.mul_le_mul hx.2 hj.2).trans (by unfold H C; decide)

def good (n : ℕ) (T : Finset ℕ) : Finset ℕ :=
  T.filter fun x => (x * (n-x)).primeFactorsList.length ≤ 4

theorem weighted_count {n : ℕ} (hn : n ∈ Icc L C) {T : Finset ℕ} (ht : T ⊆ I) :
    ∑ x ∈ T, pay (x * (n-x)) ≤ ((good n T).card : ℝ) := by
  have hsum : ((good n T).card : ℝ) = ∑ _x ∈ good n T, (1 : ℝ) := by simp
  rw [hsum, good, sum_filter]
  refine sum_le_sum fun x hx => ?_
  split
  · exact pay_le_one _
  · rename_i h
    obtain ⟨hm, hu⟩ := window_product hn (ht hx)
    exact pay_nonpos hm hu (by omega)

theorem mass_bound {n : ℕ} (hn : n ∈ Icc L C) {T : Finset ℕ} (ht : T ⊆ I) :
    1737.08 * (∑ x ∈ T, pay (x * (n-x))) ≤
      ∑ x ∈ good n T, Real.log x * Real.log (n-x : ℕ) := by
  refine le_trans (mul_le_mul_of_nonneg_left (weighted_count hn ht)
    (by norm_num : (0 : ℝ) ≤ 1737.08)) ?_
  have he : 1737.08 * ((good n T).card : ℝ) = ∑ _x ∈ good n T, (1737.08 : ℝ) := by
    simp [mul_comm]
  rw [he]
  exact sum_le_sum fun x hx =>
    (pair_weight_bounds hn (ht (mem_filter.mp hx).1)).1.le

#print axioms weighted_count
#print axioms mass_bound
end
end MixedCircle.FourFactors
