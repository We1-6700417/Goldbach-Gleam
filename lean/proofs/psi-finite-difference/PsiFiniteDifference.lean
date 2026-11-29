import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith

open Finset ArithmeticFunction

namespace PsiFiniteDifference

/-- The weighted von Mangoldt sum in the truncated zeta explicit formula. -/
noncomputable def weightedPsi (x : ℝ) : ℝ :=
  ∑ n ∈ Icc (1 : ℕ) ⌊x⌋₊, (x - (n : ℝ)) * vonMangoldt n

/-- Positive von Mangoldt weights bound the finite difference by the endpoint values of ψ. -/
theorem secant_bounds {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y - x) * Chebyshev.psi x ≤ weightedPsi y - weightedPsi x ∧
      weightedPsi y - weightedPsi x ≤ (y - x) * Chebyshev.psi y := by
  let ix := Icc (1 : ℕ) ⌊x⌋₊
  let iy := Icc (1 : ℕ) ⌊y⌋₊
  have hsub : ix ⊆ iy := Icc_subset_Icc_right (Nat.floor_mono hxy)
  have hpsi (z : ℝ) : Chebyshev.psi z = ∑ n ∈ Icc (1 : ℕ) ⌊z⌋₊, vonMangoldt n := by
    have hrange : Ioc (0 : ℕ) ⌊z⌋₊ = Icc 1 ⌊z⌋₊ := by
      ext n
      simp [Nat.succ_le_iff]
    rw [Chebyshev.psi, hrange]
  have hyw : (∑ n ∈ ix, (y - (n : ℝ)) * vonMangoldt n) ≤ weightedPsi y := by
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro n hn _
    have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff (hx.trans hxy)).mp (mem_Icc.mp hn).2
    exact mul_nonneg (sub_nonneg.mpr hny) vonMangoldt_nonneg
  have hxw : (∑ n ∈ iy, (x - (n : ℝ)) * vonMangoldt n) ≤ weightedPsi x := by
    apply sum_le_sum_of_subset_of_nonpos hsub
    intro n hn hnx
    have h1 := (mem_Icc.mp hn).1
    have hn' : ¬ (n : ℝ) ≤ x := fun hnx' =>
      hnx (mem_Icc.mpr ⟨h1, (Nat.le_floor_iff hx).mpr hnx'⟩)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hn')) vonMangoldt_nonneg
  have sum_shift (s : Finset ℕ) :
      (∑ n ∈ s, (y - (n : ℝ)) * vonMangoldt n) =
        (∑ n ∈ s, (x - (n : ℝ)) * vonMangoldt n) + (y - x) * ∑ n ∈ s, vonMangoldt n := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    ring
  rw [hpsi x, hpsi y]
  change (y - x) * (∑ n ∈ ix, vonMangoldt n) ≤ weightedPsi y - weightedPsi x ∧
    weightedPsi y - weightedPsi x ≤ (y - x) * ∑ n ∈ iy, vonMangoldt n
  constructor
  · rw [sum_shift ix] at hyw
    change weightedPsi x + (y - x) * (∑ n ∈ ix, vonMangoldt n) ≤ weightedPsi y at hyw
    linarith only [hyw]
  · have hs := sum_shift iy
    change weightedPsi y = _ at hs
    rw [hs]
    linarith only [hxw]

/-- The error of the weighted sum after its quadratic main term is removed. -/
noncomputable def weightedError (x : ℝ) : ℝ := weightedPsi x - x ^ 2 / 2

/-- Directional finite-difference certificates give a two-sided bound for the unsmoothed ψ. -/
theorem abs_psi_sub_le_of_differences {x h B : ℝ} (hh : 0 < h) (hx : h ≤ x)
    (hforward : weightedError (x + h) - weightedError x ≤ h * (B - h / 2))
    (hbackward : weightedError (x - h) - weightedError x ≤ h * (B - h / 2)) :
    |Chebyshev.psi x - x| ≤ B := by
  have hleft := (secant_bounds (sub_nonneg.mpr hx) (sub_le_self x hh.le)).2
  have hright := (secant_bounds (hh.le.trans hx) (le_add_of_nonneg_right hh.le)).1
  unfold weightedError at hforward hbackward
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_of_pos_left hh).mp
    nlinarith only [hleft, hbackward]
  · apply (mul_le_mul_iff_of_pos_left hh).mp
    nlinarith only [hright, hforward]

/-- Independent endpoint bounds of `4 * x` in a forward difference already cost `4 * √x`. -/
theorem coarse_forward_error {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    4 * Real.sqrt x ≤ h / 2 + (4 * (x + h) + 4 * x) / h := by
  have hmul : (4 * Real.sqrt x - h / 2) * h ≤ 4 * (x + h) + 4 * x := by
    nlinarith only [sq_nonneg (h - 4 * Real.sqrt x), Real.sq_sqrt hx, hh]
  linarith only [(le_div_iff₀ hh).mpr hmul]

end PsiFiniteDifference
