import PsiAnchorReplay

namespace MertensPsiFactorial

open Finset MertensFixedLog Real
open scoped ArithmeticFunction.Moebius

/-- Partial summation replaces the small-quotient log factorials by ordinary
logarithms and one boundary log factorial. -/
theorem sum_logFactorial_by_parts (a : ℕ → ℝ) (s : ℕ) :
    (∑ q ∈ Ioc 0 s, (a q - a (q + 1)) * log (q.factorial : ℝ)) =
      (∑ q ∈ Ioc 0 s, a q * log q) - a (s + 1) * log (s.factorial : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← sum_Ioc_consecutive (fun q => (a q - a (q + 1)) * log (q.factorial : ℝ))
      (Nat.zero_le s) (Nat.le_succ s), Nat.Ioc_succ_singleton, sum_singleton, ih,
      ← sum_Ioc_consecutive (fun q => a q * log q) (Nat.zero_le s) (Nat.le_succ s),
      Nat.Ioc_succ_singleton, sum_singleton]
    have hLog : log ((s + 1).factorial : ℝ) = log ((s + 1 : ℕ) : ℝ) + log (s.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity)]
    rw [hLog]
    ring

private def signedUpper (weight lo hi : ℤ) : ℤ := if 0 ≤ weight then weight * hi else weight * lo

private theorem le_signedUpper {w lo hi : ℤ} {x : ℝ} (hLo : (lo : ℝ) ≤ x) (hHi : x ≤ (hi : ℝ)) :
    (w : ℝ) * x ≤ (signedUpper w lo hi : ℝ) := by
  by_cases hw : 0 ≤ w
  · simpa only [signedUpper, ite_eq_left hw, Int.cast_mul] using
      mul_le_mul_of_nonneg_left hHi (show (0 : ℝ) ≤ w by exact_mod_cast hw)
  · simpa only [signedUpper, ite_eq_right hw, Int.cast_mul] using
      mul_le_mul_of_nonpos_left hLo (show (w : ℝ) ≤ 0 by exact_mod_cast (le_of_not_ge hw))

private def smallPartsTerm (buckets : ℕ → Interval) (m : ℕ → ℤ) (N q : ℕ) : ℤ :=
  if q ≤ 1 then 0 else
    let v := logRatioBucketed buckets q 1
    signedUpper (m (N / q)) v.lo v.hi

/-- Sum the ordinary logarithm contribution over a replayable block. -/
def anchorUpperSmallBlock (buckets : ℕ → Interval) (m : ℕ → ℤ) (N lo hi : ℕ) : ℤ :=
  ∑ q ∈ Ioc lo hi, smallPartsTerm buckets m N q

theorem anchorUpperSmallBlock_join (buckets : ℕ → Interval) (m : ℕ → ℤ) (N : ℕ)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    anchorUpperSmallBlock buckets m N a b + anchorUpperSmallBlock buckets m N b c =
      anchorUpperSmallBlock buckets m N a c :=
  sum_Ioc_consecutive _ hab hbc

/-- The one log factorial left by partial summation. -/
def anchorUpperSmallEdge (buckets : ℕ → Interval) (m : ℕ → ℤ) (N : ℕ) : ℤ :=
  let edge := logFactorialBucketed buckets N.sqrt
  signedUpper (-m (N / (N.sqrt + 1))) edge.1 edge.2

/-- The upper certificate for the small-quotient contribution. -/
def anchorUpperSmallParts (buckets : ℕ → Interval) (m : ℕ → ℤ) (N : ℕ) : ℤ :=
  anchorUpperSmallBlock buckets m N 0 N.sqrt + anchorUpperSmallEdge buckets m N

theorem smallParts_scaled_le (buckets : ℕ → Interval) (hCheck : checkLogBuckets buckets = true)
    (m : ℕ → ℤ) {N : ℕ} (hN : 0 < N)
    (hm : ∀ d : ℕ, 1 < d → d ≤ N.sqrt + 1 → m (N / d) = mertensSum (N / d)) :
    (scale : ℝ) *
      (∑ q ∈ Ioc 0 N.sqrt,
        ((mertensSum (N / q) : ℝ) - (mertensSum (N / (q + 1)) : ℝ)) * log (q.factorial : ℝ)) ≤
      (anchorUpperSmallParts buckets m N : ℝ) := by
  rw [sum_logFactorial_by_parts (fun q => (mertensSum (N / q) : ℝ)), mul_sub, mul_sum]
  simp only [anchorUpperSmallParts, anchorUpperSmallBlock, anchorUpperSmallEdge,
    Int.cast_add, Int.cast_sum]
  rw [sub_eq_add_neg]
  apply add_le_add
  · refine sum_le_sum fun q hq => ?_
    obtain ⟨hq0, hqs⟩ := mem_Ioc.mp hq
    by_cases h1 : q ≤ 1
    · have hq1 : q = 1 := by omega
      subst q
      norm_num [smallPartsTerm]
    · have hBounds : (logRatioBucketed buckets q 1).encloses (log q) := by
        simpa only [Nat.cast_one, div_one] using
          logRatioBucketed_encloses buckets hCheck (by decide) hq0
      rw [smallPartsTerm, ite_eq_right h1, hm q (by omega) (by omega), mul_left_comm]
      exact le_signedUpper (by exact_mod_cast hBounds.1) (by exact_mod_cast hBounds.2)
  · have hs := Nat.sqrt_pos.2 hN
    rw [hm (N.sqrt + 1) (by omega) (Nat.le_refl _)]
    have hBounds := logFactorialBucketed_encloses buckets hCheck hs
    have h := le_signedUpper (w := -mertensSum (N / (N.sqrt + 1))) hBounds.1 hBounds.2
    simpa only [Int.cast_neg, neg_mul, mul_left_comm (scale : ℝ)] using h

theorem psi_sub_le_of_replay_parts (buckets : ℕ → Interval) (hCheck : checkLogBuckets buckets = true)
    (m : ℕ → ℤ) {N allowance : ℕ} (hN : 0 < N)
    (hm : ∀ d : ℕ, 1 < d → d ≤ N.sqrt + 1 → m (N / d) = mertensSum (N / d))
    {large : ℤ} (hLarge : (scale : ℝ) *
      (∑ d ∈ Ioc 0 (N / (N.sqrt + 1)), (μ d : ℝ) * log (((N / d).factorial) : ℝ)) ≤ (large : ℝ))
    (hTotal : anchorUpperSmallParts buckets m N + large ≤ (scale * (N + allowance) : ℕ)) :
    Chebyshev.psi (N : ℝ) - (N : ℝ) ≤ (allowance : ℝ) := by
  have hSmall := smallParts_scaled_le buckets hCheck m hN hm
  rw [mul_sum] at hSmall hLarge
  have hAnchor : (scale : ℝ) * Chebyshev.psi (N : ℝ) ≤
      (anchorUpperSmallParts buckets m N : ℝ) + (large : ℝ) := by
    rw [psi_eq_grouped_log_factorial, mul_sum, sum_distinct_quotients N]
    apply add_le_add
    · simpa only [Int.cast_sub] using hSmall
    · refine le_trans (le_of_eq (sum_congr rfl fun d hd => ?_)) hLarge
      rw [large_anchorWeight (mem_Ioc.mp hd).1 (mem_Ioc.mp hd).2]
  have hScale : (0 : ℝ) < scale := by norm_num [scale]
  have hTotalR : (anchorUpperSmallParts buckets m N : ℝ) + (large : ℝ) ≤
      (scale : ℝ) * ((N : ℝ) + allowance) := by exact_mod_cast hTotal
  exact sub_le_iff_le_add.mpr (by
    simpa only [add_comm] using le_of_mul_le_mul_left (hAnchor.trans hTotalR) hScale)

end MertensPsiFactorial
