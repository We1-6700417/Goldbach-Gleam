import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MertensIntegerReduction

open Finset Real

private theorem log_add_div_mono {u v c : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) (hc : c ≤ 1) :
    log u + c / u ≤ log v + c / v := by
  have huPos : 0 < u := zero_lt_one.trans_le hu
  have hvPos : 0 < v := huPos.trans_le huv
  have hLog := one_sub_inv_le_log_of_pos (div_pos hvPos huPos)
  rw [log_div hvPos.ne' huPos.ne', inv_div] at hLog
  have hRatio : 0 ≤ 1 - u / v := sub_nonneg.mpr ((div_le_one hvPos).2 huv)
  have hCoeff : c / u ≤ 1 := (div_le_one huPos).2 (hc.trans hu)
  have hChange : c / u - c / v = (c / u) * (1 - u / v) := by field_simp
  have hMul := mul_le_mul_of_nonneg_right hCoeff hRatio
  linarith only [hLog, hChange, hMul]

/-- An inclusive Mertens bound at each integer transfers to the strict prime sum
at real endpoints. The required Chebyshev estimate stops at `10 ^ 13 - 1`. -/
theorem strict_upper_of_integer_endpoint {mertensConstant : ℝ}
    (transfer : ∀ n : ℕ, 10 ^ 12 ≤ n →
      (Chebyshev.psi (n : ℝ) - n) / sqrt n ≤ (6836e-9 : ℝ) * sqrt n - 1.12 →
      ∑ p ∈ (Ioc 0 n).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        log (log n) + mertensConstant + 6836e-9 / log n)
    (hInteger : ∀ n : ℕ, 10 ^ 12 ≤ n → n < 10 ^ 13 →
      Chebyshev.psi (n : ℝ) - n ≤ (6836e-9 : ℝ) * n - 1.12 * sqrt n)
    {x : ℝ} (hx12 : (10 : ℝ) ^ 12 < x) (hx13 : x ≤ (10 : ℝ) ^ 13) :
    ∑ p ∈ (range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      log (log x) + mertensConstant + 6836e-9 / log x := by
  let n : ℕ := ⌈x⌉₊ - 1
  have hCeil12 : (10 : ℕ) ^ 12 < ⌈x⌉₊ :=
    Nat.lt_ceil.mpr (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hx12)
  have hCeil13 : ⌈x⌉₊ ≤ (10 : ℕ) ^ 13 :=
    Nat.ceil_le.mpr (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hx13)
  have hCeil : ⌈x⌉₊ = n + 1 := by
    dsimp [n]
    omega
  have hn12 : 10 ^ 12 ≤ n := by omega
  have hn13 : n < 10 ^ 13 := by omega
  have hnx : (n : ℝ) < x := Nat.lt_ceil.mp (by omega)
  have hnReal : (10 : ℝ) ^ 12 ≤ (n : ℝ) := by exact_mod_cast hn12
  have hnPos : 0 < (n : ℝ) := (by norm_num : (0 : ℝ) < 10 ^ 12).trans_le hnReal
  have hEndpoint : (Chebyshev.psi (n : ℝ) - n) / sqrt n ≤
      (6836e-9 : ℝ) * sqrt n - 1.12 := by
    apply (div_le_iff₀ (sqrt_pos.2 hnPos)).2
    nlinarith only [hInteger n hn12 hn13, sq_sqrt hnPos.le]
  have hPrimes : (range ⌈x⌉₊).filter Nat.Prime = (Ioc 0 n).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_range, mem_Ioc, hCeil]
    exact ⟨fun ⟨hp, hPrime⟩ => ⟨⟨hPrime.pos, by omega⟩, hPrime⟩,
      fun ⟨⟨_, hp⟩, hPrime⟩ => ⟨by omega, hPrime⟩⟩
  have hLogN : 1 ≤ log (n : ℝ) :=
    (le_log_iff_exp_le hnPos).2 ((show exp 1 ≤ (10 : ℝ) ^ 12 by
      linarith [exp_one_lt_d9]).trans hnReal)
  have hMono := log_add_div_mono hLogN (log_le_log hnPos hnx.le)
    (by norm_num : (6836e-9 : ℝ) ≤ 1)
  rw [hPrimes]
  linarith only [transfer n hn12 hEndpoint, hMono]

end MertensIntegerReduction
