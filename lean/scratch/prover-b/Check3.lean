import Mathlib

-- abstract version of the final combination
example (S X3 X4 X5 X6 X10 A B C D E F : ℝ)
  (h1 : A - B ≤ C + D + E) (h2 : C ≤ 1.387 * S + 23.1 * X4) (h3 : D ≤ 1.387 * X3 + 15.4 * X6)
  (h4 : E ≤ 1.387 * X5 + 9.24 * X10) (b3 : X3 ≤ 0.1 * S) (b4 : X4 ≤ 0.04 * S)
  (b5 : X5 ≤ 0.04 * S) (b6 : X6 ≤ 0.01 * S) (b10 : X10 ≤ 0.01 * S) (hs0 : 0 ≤ S) :
  A - B ≤ 2.76 * S := by linarith

-- with real atoms
example (x : ℝ) (A : ℝ)
  (h1 : A - 3 ≤ Real.log 4 * Real.sqrt x + Real.sin (x ^ (3 : ℝ)⁻¹) + Real.exp (x ^ (5 : ℝ)⁻¹))
  (h2 : Real.log 4 * Real.sqrt x ≤ 1.387 * Real.sqrt x + 23.1 * x ^ (4 : ℝ)⁻¹)
  (h3 : Real.sin (x ^ (3 : ℝ)⁻¹) ≤ 1.387 * x ^ (3 : ℝ)⁻¹ + 15.4 * x ^ (6 : ℝ)⁻¹)
  (h4 : Real.exp (x ^ (5 : ℝ)⁻¹) ≤ 1.387 * x ^ (5 : ℝ)⁻¹ + 9.24 * x ^ (10 : ℝ)⁻¹)
  (b3 : x ^ (3 : ℝ)⁻¹ ≤ 0.1 * Real.sqrt x) (b4 : x ^ (4 : ℝ)⁻¹ ≤ 0.04 * Real.sqrt x)
  (b5 : x ^ (5 : ℝ)⁻¹ ≤ 0.04 * Real.sqrt x) (b6 : x ^ (6 : ℝ)⁻¹ ≤ 0.01 * Real.sqrt x)
  (b10 : x ^ (10 : ℝ)⁻¹ ≤ 0.01 * Real.sqrt x) (hs0 : 0 ≤ Real.sqrt x) :
  A - 3 ≤ 2.76 * Real.sqrt x := by linarith

-- log_rpow statement
#check @Real.log_rpow
example (x : ℝ) (hx : 0 < x) : Real.log (x ^ (3 : ℝ)⁻¹) = (3 : ℝ)⁻¹ * Real.log x := Real.log_rpow hx _
example : Real.log ((10 : ℝ) ^ (10 : ℕ)) = (10 : ℝ) * Real.log 10 := Real.log_pow _ _
