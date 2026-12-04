import PsiAnchorSmallParts

namespace MertensPsiFactorial

open Finset Real MertensFixedLog

/-- Linearizing the log factorial at a smaller integer leaves a nonnegative
remainder bounded by the square of the increment divided by the base. -/
theorem logFactorial_linear_error {q r : ℕ} (hq : 0 < q) (hqr : q ≤ r) :
    log (q.factorial : ℝ) + ((r : ℝ) - q) * log q ≤ log (r.factorial : ℝ) ∧
    log (r.factorial : ℝ) ≤
      log (q.factorial : ℝ) + ((r : ℝ) - q) * log q + ((r : ℝ) - q) ^ 2 / q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hSplit : log (q.factorial : ℝ) + ∑ i ∈ Ioc q r, log i = log (r.factorial : ℝ) := by
    rw [← sum_log_eq_log_factorial, ← sum_log_eq_log_factorial]
    exact sum_Ioc_consecutive _ (Nat.zero_le q) hqr
  have hSum : ∑ i ∈ Ioc q r, (log i - log q) =
      log (r.factorial : ℝ) - log (q.factorial : ℝ) - ((r : ℝ) - q) * log q := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub hqr]
    linarith only [hSplit]
  have hLo : 0 ≤ ∑ i ∈ Ioc q r, (log i - log q) := by
    apply sum_nonneg
    intro i hi
    rw [sub_nonneg]
    exact log_le_log hqR (by exact_mod_cast (mem_Ioc.mp hi).1.le)
  have hHi : ∑ i ∈ Ioc q r, (log i - log q) ≤ (r - q : ℝ) ^ 2 / q := by
    calc
      _ ≤ ∑ _ ∈ Ioc q r, ((r : ℝ) - q) / q := by
        apply sum_le_sum
        intro i hi
        have hiR : (0 : ℝ) < i := hqR.trans (by exact_mod_cast (mem_Ioc.mp hi).1)
        have hirR : (i : ℝ) ≤ r := by exact_mod_cast (mem_Ioc.mp hi).2
        calc
          log i - log q = log ((i : ℝ) / q) := (log_div hiR.ne' hqR.ne').symm
          _ ≤ ((i : ℝ) / q) - 1 := log_le_sub_one_of_pos (div_pos hiR hqR)
          _ = ((i : ℝ) - q) / q := by rw [sub_div, div_self hqR.ne']
          _ ≤ _ := div_le_div_of_nonneg_right (sub_le_sub_right hirR _) hqR.le
      _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub hqr, pow_two, mul_div_assoc]
  rw [hSum] at hLo hHi
  constructor <;> linarith only [hLo, hHi]

/-- Log-factorial sums with signed weights can be bounded using just the zeroth
and first moments and the total positive weight. -/
theorem logFactorial_weighted_moment {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (r : ι → ℕ) {q u : ℕ} (hq : 0 < q)
    (hr : ∀ d ∈ s, q ≤ r d ∧ r d ≤ u) :
    (∑ d ∈ s, w d * log ((r d).factorial : ℝ)) ≤
      (∑ d ∈ s, w d) * log (q.factorial : ℝ) +
        (∑ d ∈ s, w d * ((r d : ℝ) - q)) * log q +
        (∑ d ∈ s, max (w d) 0) * (((u : ℝ) - q) ^ 2 / q) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  calc
    _ ≤ ∑ d ∈ s, (w d * log (q.factorial : ℝ) + w d * ((r d : ℝ) - q) * log q +
        max (w d) 0 * (((u : ℝ) - q) ^ 2 / q)) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hqd, hdu⟩ := hr d hd
      obtain ⟨hLo, hHi⟩ := logFactorial_linear_error hq hqd
      by_cases hw : 0 ≤ w d
      · have hqdR : (q : ℝ) ≤ r d := by exact_mod_cast hqd
        have hduR : (r d : ℝ) ≤ u := by exact_mod_cast hdu
        have hErr : ((r d : ℝ) - q) ^ 2 / q ≤ ((u : ℝ) - q) ^ 2 / q :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (sub_nonneg.mpr hqdR) (sub_le_sub_right hduR _) 2) hqR.le
        rw [max_eq_left hw]
        calc
          _ ≤ w d * (log (q.factorial : ℝ) + ((r d : ℝ) - q) * log q +
                ((u : ℝ) - q) ^ 2 / q) := mul_le_mul_of_nonneg_left
                  (hHi.trans (by linarith only [hErr])) hw
          _ = _ := by ring
      · rw [max_eq_right (le_of_not_ge hw), zero_mul, add_zero]
        calc
          _ ≤ w d * (log (q.factorial : ℝ) + ((r d : ℝ) - q) * log q) :=
            mul_le_mul_of_nonpos_left hLo (le_of_not_ge hw)
          _ = _ := by ring
    _ = _ := by simp only [sum_add_distrib, sum_mul]

def logFactorialMomentUpper (buckets : ℕ → Interval) (weight moment : ℤ)
    (positive base upper : ℕ) : ℤ :=
  let lb := logRatioBucketed buckets base 1
  let fb := logFactorialBucketed buckets base
  signedUpper weight fb.1 fb.2 + signedUpper moment lb.lo lb.hi +
    (ceilDiv (scale * positive * (upper - base) ^ 2) base : ℤ)

theorem scaled_logFactorial_weighted_moment {ι : Type*} (s : Finset ι)
    (buckets : ℕ → Interval) (hBuckets : checkLogBuckets buckets = true)
    (w : ι → ℤ) (r : ι → ℕ) {q u : ℕ} (hq : 0 < q) (hqu : q ≤ u)
    (hr : ∀ d ∈ s, q ≤ r d ∧ r d ≤ u) :
    (scale : ℝ) * (∑ d ∈ s, (w d : ℝ) * log ((r d).factorial : ℝ)) ≤
      (logFactorialMomentUpper buckets (∑ d ∈ s, w d)
        (∑ d ∈ s, w d * ((r d : ℤ) - q)) (∑ d ∈ s, (w d).toNat) q u : ℝ) := by
  have hPos : (∑ d ∈ s, max (w d : ℝ) 0) = ((∑ d ∈ s, (w d).toNat : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro d _
    by_cases h : 0 ≤ w d
    · rw [max_eq_left (by exact_mod_cast h), ← Int.cast_natCast, Int.toNat_of_nonneg h]
    · rw [max_eq_right (by exact_mod_cast le_of_not_ge h), Int.toNat_of_nonpos (le_of_not_ge h)]
      norm_num
  have hLog : (logRatioBucketed buckets q 1).encloses (log q) := by
    simpa only [Nat.cast_one, div_one] using logRatioBucketed_encloses buckets hBuckets (by decide) hq
  have hFactorial := logFactorialBucketed_encloses buckets hBuckets hq
  have hWeight := le_signedUpper (w := ∑ d ∈ s, w d) hFactorial.1 hFactorial.2
  have hMoment := le_signedUpper (w := ∑ d ∈ s, w d * ((r d : ℤ) - q))
    (by exact_mod_cast hLog.1) (by exact_mod_cast hLog.2)
  have hRemainder := div_le_ceil (scale * (∑ d ∈ s, (w d).toNat) * (u - q) ^ 2) hq
  have hScale : 0 ≤ (scale : ℝ) := Nat.cast_nonneg _
  have h := mul_le_mul_of_nonneg_left
    (logFactorial_weighted_moment s (fun d => (w d : ℝ)) r hq hr) hScale
  rw [hPos] at h
  push_cast at hWeight hMoment
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hqu] at hRemainder
  simp only [logFactorialMomentUpper, Int.cast_add, Int.cast_natCast]
  refine h.trans ?_
  convert add_le_add (add_le_add hWeight hMoment) hRemainder using 1
  ring

open scoped ArithmeticFunction.Moebius

def momentLargeBlockUpper (buckets : ℕ → Interval) (w : ℕ → ℤ) (N lo hi : ℕ) : ℤ :=
  let q := N / hi
  logFactorialMomentUpper buckets (∑ d ∈ Ioc lo hi, w d)
    (∑ d ∈ Ioc lo hi, w d * (((N / d : ℕ) : ℤ) - q))
    (∑ d ∈ Ioc lo hi, (w d).toNat) q (N / (lo + 1))

theorem momentLargeBlock_scaled_le (buckets : ℕ → Interval) (hBuckets : checkLogBuckets buckets = true)
    (w : ℕ → ℤ) (N : ℕ) {lo hi : ℕ} (hlo : lo < hi) (hhi : hi ≤ N)
    (hw : ∀ d ∈ Ioc lo hi, w d = μ d) :
    (scale : ℝ) * (∑ d ∈ Ioc lo hi, (μ d : ℝ) * log (((N / d).factorial) : ℝ)) ≤
      (momentLargeBlockUpper buckets w N lo hi : ℝ) := by
  have hsum : (∑ d ∈ Ioc lo hi, (μ d : ℝ) * log (((N / d).factorial) : ℝ)) =
      ∑ d ∈ Ioc lo hi, (w d : ℝ) * log (((N / d).factorial) : ℝ) := by
    exact sum_congr rfl (fun d hd => by rw [hw d hd])
  rw [hsum]
  refine scaled_logFactorial_weighted_moment (Ioc lo hi) buckets hBuckets w (fun d => N / d)
    (Nat.div_pos hhi (by omega)) (Nat.div_le_div_left (by omega) (by omega)) ?_
  intro d hd
  obtain ⟨hdlo, hdhi⟩ := mem_Ioc.mp hd
  exact ⟨Nat.div_le_div_left hdhi (by omega), Nat.div_le_div_left (by omega) (by omega)⟩

/-- A replayable geometric grid for the divisor index. With zero fuel, compute
the remaining contribution by the termwise checker. -/
def momentLargeReplay (buckets : ℕ → Interval) (w : ℕ → ℤ) (N divisor hi : ℕ) : ℕ → ℕ → ℤ
  | 0, lo => anchorUpperLargeBlockWithWeights buckets w N lo hi
  | fuel + 1, lo =>
    if lo < hi then
      let middle := min hi (lo + max 1 ((lo + 1) / divisor))
      momentLargeBlockUpper buckets w N lo middle + momentLargeReplay buckets w N divisor hi fuel middle
    else 0

theorem momentLargeReplay_scaled_le (buckets : ℕ → Interval) (hBuckets : checkLogBuckets buckets = true)
    (w : ℕ → ℤ) (N divisor : ℕ) {hi : ℕ} (hhi : hi ≤ N) (fuel lo : ℕ)
    (hw : ∀ d ∈ Ioc lo hi, w d = μ d) :
    (scale : ℝ) * (∑ d ∈ Ioc lo hi, (μ d : ℝ) * log (((N / d).factorial) : ℝ)) ≤
      (momentLargeReplay buckets w N divisor hi fuel lo : ℝ) := by
  induction fuel generalizing lo with
  | zero => exact largeBlock_scaled_le_withWeights buckets hBuckets w N lo hi hw
  | succ fuel ih =>
    rw [momentLargeReplay]
    by_cases hlo : lo < hi
    · rw [ite_eq_left hlo, Int.cast_add]
      let m := min hi (lo + max 1 ((lo + 1) / divisor))
      have hlm : lo < m := by dsimp only [m]; omega
      have hmh : m ≤ hi := min_le_left _ _
      rw [← sum_Ioc_consecutive (f := fun d : ℕ => (μ d : ℝ) * log (((N / d).factorial) : ℝ))
        hlm.le hmh, mul_add]
      exact add_le_add (momentLargeBlock_scaled_le buckets hBuckets w N hlm (hmh.trans hhi)
        (fun d hd => hw d (mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2.trans hmh⟩)))
        (ih m (fun d hd => hw d (mem_Ioc.mpr ⟨hlm.trans (mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2⟩)))
    · simp [hlo, Finset.Ioc_eq_empty hlo]

end MertensPsiFactorial
