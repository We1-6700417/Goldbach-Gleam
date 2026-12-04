import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MertensAdaptiveGrid

noncomputable def allowance (n : ℝ) : ℝ := 6836e-9 * n - 1.12 * Real.sqrt n

theorem allowance_mono {x y : ℝ} (hx : 10 ^ 12 ≤ x) (hxy : x ≤ y) :
    allowance x ≤ allowance y := by
  have hsx : 1000000 ≤ Real.sqrt x := by
    calc
      1000000 = Real.sqrt (10 ^ 12) := by
        rw [show (10 : ℝ) ^ 12 = (1000000 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  have hsy := Real.sqrt_le_sqrt hxy
  have hfactor : 0 ≤ 6836e-9 * (Real.sqrt y + Real.sqrt x) - 1.12 := by
    linarith
  have hprod := mul_nonneg (sub_nonneg.mpr hsy) hfactor
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have hy0 := hx0.trans hxy
  unfold allowance
  nlinarith only [hprod, Real.sq_sqrt hx0, Real.sq_sqrt hy0]

/-- The left endpoint supplies the budget for the whole closed cell. -/
theorem of_endpoint {a b x : ℝ} (hlo : 10 ^ 12 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    (hcheck : Chebyshev.psi b - a ≤ allowance a) : Chebyshev.psi x - x ≤ allowance x := by
  have hmono := Chebyshev.psi_mono hxb
  have hleft : Chebyshev.psi x - x ≤ Chebyshev.psi b - a := by linarith
  exact hleft.trans (hcheck.trans (allowance_mono hlo hax))

set_option maxRecDepth 4096 in
/-- An outward-rounded endpoint bound suffices for a variable-width grid cell. -/
theorem of_scaled_endpoint {a b : ℕ} {x : ℝ} {scale scaledPsi : ℤ}
    (hlo : 10 ^ 12 ≤ a) (hax : (a : ℝ) ≤ x) (hxb : x ≤ b)
    (hscale : 0 < scale) (hpsi : (scale : ℝ) * Chebyshev.psi b ≤ scaledPsi)
    (hcheck : 1000000000 * (scaledPsi - scale * (a : ℤ)) ≤
      scale * (6836 * (a : ℤ) - 1120000000 * ((Nat.sqrt a : ℤ) + 1))) :
    Chebyshev.psi x - x ≤ allowance x := by
  have hroot := Real.real_sqrt_le_nat_sqrt_succ (a := a)
  have hcast := (Int.cast_le (R := ℝ)).2 hcheck
  have hcheckR : 1000000000 * ((scaledPsi : ℝ) - (scale : ℝ) * (a : ℝ)) ≤
      (scale : ℝ) * (6836 * (a : ℝ) - 1120000000 * ((Nat.sqrt a : ℝ) + 1)) := by
    simpa only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
      Int.cast_one] using hcast
  have hscaleR : 0 < (scale : ℝ) := Int.cast_pos.mpr hscale
  have hmiddle : Chebyshev.psi b - a ≤
      6836e-9 * (a : ℝ) - 1.12 * ((Nat.sqrt a : ℝ) + 1) := by
    apply le_of_mul_le_mul_left _ hscaleR
    calc
      (scale : ℝ) * (Chebyshev.psi b - a) =
          (scale : ℝ) * Chebyshev.psi b - (scale : ℝ) * a := mul_sub _ _ _
      _ ≤ (scaledPsi : ℝ) - (scale : ℝ) * a := sub_le_sub_right hpsi _
      _ ≤ (scale : ℝ) * (6836 * (a : ℝ) - 1120000000 * ((Nat.sqrt a : ℝ) + 1)) /
          1000000000 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000)).2
        rw [mul_comm _ (1000000000 : ℝ)]
        exact hcheckR
      _ = (scale : ℝ) * (6836e-9 * (a : ℝ) - 1.12 * ((Nat.sqrt a : ℝ) + 1)) := by
        rw [mul_div_assoc, sub_div, mul_comm (6836 : ℝ), mul_div_assoc,
          mul_comm (1120000000 : ℝ), mul_div_assoc,
          mul_comm (a : ℝ), mul_comm ((Nat.sqrt a : ℝ) + 1)]
        norm_num
  have haR : (10 : ℝ) ^ 12 ≤ a := by exact_mod_cast hlo
  have hallow : 6836e-9 * (a : ℝ) - 1.12 * ((Nat.sqrt a : ℝ) + 1) ≤ allowance a := by
    unfold allowance
    linarith only [hroot]
  exact of_endpoint haR hax hxb (hmiddle.trans hallow)

/-- Consecutive endpoints need only supply the local integer budget and their upper ψ bounds. -/
theorem of_scaled_grid {g : ℕ → ℕ} {upper : ℕ → ℤ} {scale : ℤ} {cells : ℕ}
    (hscale : 0 < scale) (hFirst : 10 ^ 12 ≤ g 0) (hgrid : Monotone g)
    (hcover : ∀ i < cells,
      1000000000 * (upper (i + 1) - scale * (g i : ℤ)) ≤
        scale * (6836 * (g i : ℤ) - 1120000000 * ((Nat.sqrt (g i) : ℤ) + 1)))
    (hpsi : ∀ i ≤ cells, (scale : ℝ) * Chebyshev.psi (g i) ≤ upper i)
    (hcount : 0 < cells) {x : ℝ} (hlo : (g 0 : ℝ) ≤ x) (hhi : x ≤ g cells) :
    Chebyshev.psi x - x ≤ allowance x := by
  induction cells with
  | zero => exact (Nat.lt_irrefl 0 hcount).elim
  | succ cells ih =>
    by_cases hx : (g cells : ℝ) ≤ x
    · exact of_scaled_endpoint (hFirst.trans (hgrid (Nat.zero_le cells))) hx hhi hscale
        (hpsi (cells + 1) (Nat.le_refl _)) (hcover cells (Nat.lt_succ_self _))
    · have hc : 0 < cells := Nat.pos_of_ne_zero (fun hz => hx (hz.symm ▸ hlo))
      exact ih (fun i hi => hcover i (hi.trans (Nat.lt_succ_self _)))
        (fun i hi => hpsi i (hi.trans (Nat.le_succ _))) hc (le_of_not_ge hx)

end MertensAdaptiveGrid
