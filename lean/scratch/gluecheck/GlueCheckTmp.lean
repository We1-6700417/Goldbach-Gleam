import Mathlib
import ResearchSupport.Defs

-- (a) cut-7e2611df from cut-6692165c and cut-0bd618e7
example (h1 : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (15 : ℕ) → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) (h2 : have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2) : ∀ (x1 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x1 → x1 ≤ Real.exp (100 : ℝ) → ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) + 6836e-9 / Real.log x1 := by
  have h1' : ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (15 : ℕ) → ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ) ≤ Real.log (Real.log x2) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) + 6836e-9 / Real.log x2 := h1
  have h2' : ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ) ≤ Real.log (Real.log x2) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x4 : ℕ) : ℝ))) + 6836e-9 / Real.log x2 := h2
  intro x hx0 hx1
  by_cases hx : x ≤ (10 : ℝ) ^ (15 : ℕ)
  · exact h1' x hx0 hx
  · exact h2' x (lt_of_not_ge hx)

-- (b) cut-beaa3a0a (lower bound on [1e6, 1e10]) from the two two-sided pieces
example (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (8 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (8 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) : ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 := by
  intro x hxlo hxhi
  by_cases hx : x ≤ (10 : ℝ) ^ (8 : ℕ)
  · exact (abs_le.mp (h1 x hxlo hx)).1
  · exact (abs_le.mp (h2 x (le_of_lt (lt_of_not_ge hx)) hxhi)).1

-- (c) cut-44924341 (lower bound on [1e10, 1e19]) from the two two-sided pieces
example (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 := by
  intro x hxlo hxhi
  by_cases hx : x ≤ (10 : ℝ) ^ (14 : ℕ)
  · exact (abs_le.mp (h1 x hxlo hx)).1
  · exact (abs_le.mp (h2 x (le_of_lt (lt_of_not_ge hx)) hxhi)).1

-- (d) cut-2e9a920e (upper bound on [1e14, 1e19]) from three upper pieces
example (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (15 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (17 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) (h3 : ∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1 := by
  intro x hxlo hxhi
  by_cases hx : x ≤ (10 : ℝ) ^ (15 : ℕ)
  · exact h1 x hxlo hx
  · by_cases hy : x ≤ (10 : ℝ) ^ (17 : ℕ)
    · exact h2 x (le_of_lt (lt_of_not_ge hx)) hy
    · exact h3 x (le_of_lt (lt_of_not_ge hy)) hxhi

-- (e) cut-3034fd8e (two-sided on [1e15, 1e19]) from two upper pieces and one lower piece
example (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (17 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) (h2 : ∀ (x1 : ℝ), (10 : ℝ) ^ (17 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → Chebyshev.psi x1 - x1 ≤ 0.94 * √x1) (h3 : ∀ (x1 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → x1 - Chebyshev.psi x1 ≤ 0.94 * √x1) : ∀ (x1 : ℝ), (10 : ℝ) ^ (15 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
  intro x hxlo hxhi
  apply abs_le.mpr
  constructor
  · have hN : (10 : ℕ) ^ (14 : ℕ) ≤ (10 : ℕ) ^ (15 : ℕ) := by decide
    have h14 : (10 : ℝ) ^ (14 : ℕ) ≤ x :=
      (by exact_mod_cast hN : (10 : ℝ) ^ (14 : ℕ) ≤ (10 : ℝ) ^ (15 : ℕ)).trans hxlo
    have h : x - Chebyshev.psi x ≤ 0.94 * √x := h3 x h14 hxhi
    linarith
  · by_cases hx : x ≤ (10 : ℝ) ^ (17 : ℕ)
    · exact h1 x hxlo hx
    · exact h2 x (le_of_lt (lt_of_not_ge hx)) hxhi

-- (f) cut-205278aa (Lambda-sum form on [5e10, 1e11]) from the real-valued two-sided piece
example (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (14 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) : ∀ (x1 : ℕ), (50000000000 : ℕ) ≤ x1 → x1 ≤ (10 : ℕ) ^ (11 : ℕ) → |∑ x4 ∈ Finset.range (x1 + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 - ↑x1| ≤ (94 / 100 : ℝ) * √↑x1 := by
  intro n hn0 hn1
  have hn0' : (10 : ℝ) ^ (10 : ℕ) ≤ (n : ℝ) := by
    have hN : (10 : ℕ) ^ (10 : ℕ) ≤ 50000000000 := by decide
    exact_mod_cast hN.trans hn0
  have hn1' : (n : ℝ) ≤ (10 : ℝ) ^ (14 : ℕ) := by
    have hN : (10 : ℕ) ^ (11 : ℕ) ≤ (10 : ℕ) ^ (14 : ℕ) := by decide
    exact_mod_cast hn1.trans hN
  have h := h1 (n : ℝ) hn0' hn1'
  have hr : Finset.Icc 0 n = Finset.range (n + (1 : ℕ)) := by
    ext x
    simp
  have e : ∑ x4 ∈ Finset.range (n + (1 : ℕ)), ArithmeticFunction.vonMangoldt x4 = Chebyshev.psi (n : ℝ) := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, hr]
  rw [e]
  convert h using 1 <;> norm_num
