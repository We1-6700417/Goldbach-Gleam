import PrimePlusThree

open Finset Real
namespace MixedCircle.PrimePlusThree
noncomputable section

def inside (T : Finset ℕ) := T.filter (fun x => x ∈ I)

def kept (n : ℕ) (T : Finset ℕ) := good n (inside T)

def net (n : ℕ) (T : Finset ℕ) (v : ℕ → ℝ) :=
  (∑ x ∈ T, v x * pay 192 (n-x)) - ∑ x ∈ T, if x ∈ I then 0 else v x

theorem boundary_debit (n : ℕ) (T : Finset ℕ) (v : ℕ → ℝ) (hv : ∀ x ∈ T, 0 ≤ v x) :
    net n T v ≤ ∑ x ∈ inside T, v x * pay 192 (n-x) := by
  rw [net, inside, sum_filter, ← sum_sub_distrib]
  apply sum_le_sum
  intro x hx
  by_cases h : x ∈ I
  · simp only [h, ite_true, sub_zero, le_refl]
  · simp only [h, ite_false]
    exact sub_nonpos.mpr (mul_le_of_le_one_right (hv x hx) (pay_le_one (by decide) _))

theorem count_after_debit {n : ℕ} (hn : n ∈ Icc L C) (T : Finset ℕ) (v : ℕ → ℝ)
    (hp : ∀ x ∈ T, x.Prime) (hv : ∀ x ∈ T, v x ∈ Set.Icc (0:ℝ) 42)
    (h : 42 * (297150726367904:ℝ) < net n T v) :
    297150726367905 ≤ (kept n T).card := by
  have ht : inside T ⊆ I.filter Nat.Prime := by
    intro x hx
    obtain ⟨hx',hi⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hi,hp x hx'⟩
  have hb := boundary_debit n T v fun x hx => (hv x hx).1
  have hu := smooth_count (by decide : 124 ≤ 192) hn ht v
    (fun x hx => hv x (mem_filter.mp hx).1)
  have hc : (297150726367904:ℝ) < (kept n T).card :=
    lt_of_mul_lt_mul_left ((h.trans_le hb).trans_le hu) (by norm_num)
  exact Nat.succ_le_of_lt (by exact_mod_cast hc)

private theorem log_J {q : ℕ} (hq : q ∈ J) : 42 ≤ log q := by
  have hpow : Real.exp 42 < 2746994889972252672 := by
    rw [show (42 : ℝ) = (42 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 42)
      (by norm_num)
  have h : (2746994889972252672 : ℝ) ≤ q := by
    norm_cast
    exact (mem_Icc.mp hq).1
  exact (Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < q)).mpr (hpow.le.trans h)

theorem mass_after_debit {n : ℕ} (hn : n ∈ Icc L C) (T : Finset ℕ) (v : ℕ → ℝ)
    (hv : ∀ x ∈ T, 0 ≤ v x ∧ v x ≤ log x) :
    42 * net n T v ≤ ∑ x ∈ kept n T, log x * log (n-x : ℕ) := by
  have hb := boundary_debit n T v fun x hx => (hv x hx).1
  refine (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 42)).trans ?_
  rw [mul_sum, kept, good, sum_filter]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hx',hi⟩ := mem_filter.mp hx
  obtain ⟨hlo,hhi⟩ := hv x hx'
  have hj := (reflection hn hi).2
  split
  · have hf := mul_le_of_le_one_right hlo (pay_le_one (by decide : 124 ≤ 192) (n-x))
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_right (hf.trans hhi) (by norm_num : (0:ℝ) ≤ 42)).trans ?_
    exact mul_le_mul_of_nonneg_left (log_J hj) (hlo.trans hhi)
  · rename_i h
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonneg_of_nonpos hlo
      (pay_nonpos (by decide : 124 ≤ 192) hj (by omega)))

#print axioms count_after_debit
#print axioms mass_after_debit
end
end MixedCircle.PrimePlusThree
