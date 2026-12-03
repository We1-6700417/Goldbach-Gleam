import PsiFactorialBounds
import PsiFixedLog
import Mathlib.Analysis.Real.Pi.Bounds

namespace MertensFixedLog

open Real

private def stirlingBounds (n : ℕ) (main : Interval) (constLo constHi : ℕ) : ℤ × ℤ :=
  let coefficient := 2 * n + 1
  let lo := coefficient * main.lo / 2 + constLo / 2
  let hi := ceilDiv (coefficient * main.hi) 2 + ceilDiv constHi 2 + ceilDiv scale (12 * n)
  ((lo : ℤ) - (scale * n : ℕ), (hi : ℤ) - (scale * n : ℕ))

private theorem stirlingBounds_enclose {n : ℕ} (hn : 0 < n) {main : Interval}
    {constLo constHi : ℕ} (hMain : main.encloses (log (n : ℝ)))
    (hLo : (constLo : ℝ) ≤ (scale : ℝ) * log (2 * π))
    (hHi : (scale : ℝ) * log (2 * π) ≤ (constHi : ℝ)) :
    ((stirlingBounds n main constLo constHi).1 : ℝ) ≤ (scale : ℝ) * log (n.factorial : ℝ) ∧
      (scale : ℝ) * log (n.factorial : ℝ) ≤ ((stirlingBounds n main constLo constHi).2 : ℝ) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hScale : 0 ≤ (scale : ℝ) := Nat.cast_nonneg _
  have hMainL := div_floor_le ((2 * n + 1) * main.lo) (by decide : 0 < (2 : ℕ))
  have hMainU := div_le_ceil ((2 * n + 1) * main.hi) (by decide : 0 < (2 : ℕ))
  have hWeight : 0 ≤ 2 * (n : ℝ) + 1 := by positivity
  have hMainScaledL := mul_le_mul_of_nonneg_left hMain.1 hWeight
  have hMainScaledU := mul_le_mul_of_nonneg_left hMain.2 hWeight
  have hConstL := div_floor_le constLo (by decide : 0 < (2 : ℕ))
  have hConstU := div_le_ceil constHi (by decide : 0 < (2 : ℕ))
  have hRem := div_le_ceil scale (show 0 < 12 * n by positivity)
  have hFactL := mul_le_mul_of_nonneg_left (Stirling.le_log_factorial_stirling hn.ne') hScale
  have hFactU := mul_le_mul_of_nonneg_left (MertensPsiFactorial.log_factorial_le_stirling hn) hScale
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hMainL hMainU hRem
  simp only [Nat.cast_ofNat] at hConstL hConstU
  have hRemScaled : (scale : ℝ) * (1 / (12 * (n : ℝ))) ≤ (ceilDiv scale (12 * n) : ℝ) := by
    rw [← mul_div_assoc, mul_one]
    exact hRem
  simp only [stirlingBounds, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Nat.cast_mul, Nat.cast_add]
  constructor
  · linarith only [hMainL, hMainScaledL, hConstL, hLo, hFactL]
  · linarith only [hMainU, hMainScaledU, hConstU, hHi, hRemScaled, hFactU]

private def stirlingConstLo : ℕ := 2069265598652670
private def stirlingConstHi : ℕ := 2069265634491249

private def logFactorialOfLog (n : ℕ) (main : Interval) : ℤ × ℤ :=
  stirlingBounds n main stirlingConstLo stirlingConstHi

private theorem logFactorialOfLog_encloses {n : ℕ} (hn : 0 < n) {main : Interval}
    (hMain : main.encloses (log (n : ℝ))) :
    ((logFactorialOfLog n main).1 : ℝ) ≤ (scale : ℝ) * log (n.factorial : ℝ) ∧
      (scale : ℝ) * log (n.factorial : ℝ) ≤ ((logFactorialOfLog n main).2 : ℝ) := by
  have hPiLo : log ((62831852 : ℝ) / 10000000) ≤ log (2 * π) :=
    log_le_log (by norm_num) (by linarith only [Real.pi_gt_d20])
  have hPiHi : log (2 * π) ≤ log ((62831854 : ℝ) / 10000000) :=
    log_le_log (by positivity) (by linarith only [Real.pi_lt_d20])
  have hScale : 0 ≤ (scale : ℝ) := Nat.cast_nonneg _
  have hLo := (logRatio_encloses (u := 62831852) (v := 10000000) (by decide) (by decide)).1
  have hHi := (logRatio_encloses (u := 62831854) (v := 10000000) (by decide) (by decide)).2
  rw [← show stirlingConstLo = (logRatio 62831852 10000000).lo by decide] at hLo
  rw [← show stirlingConstHi = (logRatio 62831854 10000000).hi by decide] at hHi
  exact stirlingBounds_enclose hn hMain
    (hLo.trans (mul_le_mul_of_nonneg_left hPiLo hScale))
    ((mul_le_mul_of_nonneg_left hPiHi hScale).trans hHi)

def logFactorial (n : ℕ) : ℤ × ℤ := logFactorialOfLog n (logRatio n 1)

/-- Directed integer bounds for the scaled log factorial used in the Möbius sum. -/
theorem logFactorial_encloses {n : ℕ} (hn : 0 < n) :
    ((logFactorial n).1 : ℝ) ≤ (scale : ℝ) * log (n.factorial : ℝ) ∧
      (scale : ℝ) * log (n.factorial : ℝ) ≤ ((logFactorial n).2 : ℝ) := by
  apply logFactorialOfLog_encloses hn
  simpa only [Nat.cast_one, div_one] using logRatio_encloses (by decide) hn

def logFactorialBucketed (table : ℕ → Interval) (n : ℕ) : ℤ × ℤ :=
  logFactorialOfLog n (logRatioBucketed table n 1)

theorem logFactorialBucketed_encloses (table : ℕ → Interval) (hCheck : checkLogBuckets table = true)
    {n : ℕ} (hn : 0 < n) :
    ((logFactorialBucketed table n).1 : ℝ) ≤ (scale : ℝ) * log (n.factorial : ℝ) ∧
      (scale : ℝ) * log (n.factorial : ℝ) ≤ ((logFactorialBucketed table n).2 : ℝ) := by
  apply logFactorialOfLog_encloses hn
  simpa only [Nat.cast_one, div_one] using logRatioBucketed_encloses table hCheck (by decide) hn

end MertensFixedLog
