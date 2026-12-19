import MixedOrthogonality

namespace MixedCircle

theorem first_window_square_exceeds_target
    {n p : ℕ} (hn : n ∈ Finset.Icc L C) (hp : p ∈ I) :
    n < p ^ 2 := by
  have hnC : n ≤ C := (Finset.mem_Icc.mp hn).2
  have hpH : H / 2 < p := (Finset.mem_Ioc.mp hp).1
  have hpl : 500000000000000000 < p := by simpa [H] using hpH
  have hpR : (500000000000000000 : ℝ) < (p : ℝ) := by exact_mod_cast hpl
  have hp2R : (500000000000000000 : ℝ)^2 < (p : ℝ)^2 := by
    nlinarith [sq_nonneg ((p : ℝ) - 500000000000000000)]
  have hnR : (n : ℝ) ≤ (C : ℝ) := by exact_mod_cast hnC
  have hCR : (C : ℝ) < (500000000000000000 : ℝ)^2 := by norm_num [C]
  have hltR : (n : ℝ) < (p : ℝ)^2 := hnR.trans_lt (hCR.trans hp2R)
  exact_mod_cast hltR

end MixedCircle
