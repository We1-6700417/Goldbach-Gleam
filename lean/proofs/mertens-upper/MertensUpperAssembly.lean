import Mathlib
import Conjectures.Cuts.Task7beeddf299b6c1a134d9ee3f
import Conjectures.Cuts.Task0bd618e7ccb28ef21fdf6501

/-!
The two community modules come from `CGandGameEngineLearner/goldbach-proofs`
at `e55f64b25c0c67ffaa128397db985d1e37bb21a8`. The full interval in
`full_interval_iff_lower` is the statement of `L-goldbach-cut-7e2611df8d15610ba31960b9`.
-/

namespace MertensUpperAssembly

noncomputable def mertensConstant : ℝ :=
  Real.eulerMascheroniConstant +
    ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))

def UpperBound (x : ℝ) : Prop :=
  (∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
    Real.log (Real.log x) + mertensConstant + 6836e-9 / Real.log x

theorem upper_above_ten13 {x : ℝ} (hx : (10 : ℝ) ^ 13 < x) : UpperBound x := by
  by_cases hx15 : x ≤ (10 : ℝ) ^ 15
  · exact Conjectures.Cuts.Task7beeddf299b6c1a134d9ee3f x hx hx15
  · exact Conjectures.Cuts.Task0bd618e7ccb28ef21fdf6501 x (lt_of_not_ge hx15)

theorem full_interval_iff_lower :
    (∀ x : ℝ, (10 : ℝ) ^ 12 < x → x ≤ Real.exp 100 → UpperBound x) ↔
    (∀ x : ℝ, (10 : ℝ) ^ 12 < x → x ≤ (10 : ℝ) ^ 13 → UpperBound x) := by
  constructor
  · intro hFull x hx12 hx13
    have hExp : (10 : ℝ) ^ 13 ≤ Real.exp 100 := by
      calc
        (10 : ℝ) ^ 13 ≤ (2 : ℝ) ^ 100 := by norm_num
        _ ≤ (Real.exp 1) ^ 100 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 100
        _ = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
    exact hFull x hx12 (hx13.trans hExp)
  · intro hLower x hx12 _
    by_cases hx13 : x ≤ (10 : ℝ) ^ 13
    · exact hLower x hx12 hx13
    · exact upper_above_ten13 (lt_of_not_ge hx13)

end MertensUpperAssembly
