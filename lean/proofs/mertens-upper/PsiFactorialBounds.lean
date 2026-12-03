import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.Linarith

namespace MertensPsiFactorial

open Filter Real Stirling
open scoped Topology

private theorem log_stirlingSeq_le {n : ℕ} (hn : 0 < n) :
    log (stirlingSeq n) ≤ log (√π) + 1 / (12 * (n : ℝ)) := by
  let f (k : ℕ) := log (stirlingSeq (n + k))
  let g (k : ℕ) := (1 : ℝ) / (12 * ((n + k : ℕ) : ℝ))
  have hmono : Monotone (fun k => f k - g k) := by
    apply monotone_nat_of_le_succ
    intro k
    have hm : (0 : ℝ) < ↑(n + k : ℕ) := by exact_mod_cast Nat.add_pos_left hn k
    have hm1 : (0 : ℝ) < ↑(n + k : ℕ) + 1 := by linarith
    have hstep := log_stirlingSeq_sdiff_le (n + k)
    have hd : g k - g (k + 1) = 1 / (12 * ((n + k : ℕ) : ℝ) * (((n + k : ℕ) : ℝ) + 1)) := by
      simp only [g, Nat.cast_add, Nat.cast_one] at hm hm1 ⊢
      field_simp
      ring
    change f k - f (k + 1) ≤ _ at hstep
    have hstep' : f k - f (k + 1) ≤ g k - g (k + 1) := by
      rw [hd]
      simpa only [Nat.cast_add, Nat.cast_one] using hstep
    linarith only [hstep']
  have hAtTop : Tendsto (fun k : ℕ => n + k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left k n) tendsto_id
  have hf : Tendsto f atTop (𝓝 (log (√π))) :=
    (continuousAt_log (by positivity : √π ≠ 0)).tendsto.comp
      (tendsto_stirlingSeq_sqrt_pi.comp hAtTop)
  have hdenom : Tendsto (fun k : ℕ => (12 : ℝ) * ((n + k : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hAtTop).const_mul_atTop (by norm_num)
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa only [g, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hdenom
  have h : f 0 - g 0 ≤ log (√π) - 0 :=
    ge_of_tendsto (hf.sub hg) (Eventually.of_forall fun k => hmono (Nat.zero_le k))
  simp only [f, g, Nat.add_zero, sub_zero] at h
  linarith only [h]

/-- Effective upper Stirling bound for log factorials in the Möbius anchor. -/
theorem log_factorial_le_stirling {n : ℕ} (hn : 0 < n) :
    log (n.factorial : ℝ) ≤
      (n : ℝ) * log n - n + log n / 2 + log (2 * π) / 2 + 1 / (12 * (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := log_stirlingSeq_le hn
  rw [log_stirlingSeq_formula, log_div hn0 (exp_ne_zero _), log_exp,
    log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0, log_sqrt pi_nonneg] at h
  rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) pi_ne_zero]
  linarith only [h]

end MertensPsiFactorial
