import BoxAverage

open MeasureTheory
namespace MixedCircle
noncomputable section

/-! A fully kernel-checked baseline for route 2.

The energy argument controls a coefficient on any measurable subset of the
unit interval by `117 H`.  This is deliberately a coarse bound.  The target
would need a bound of order `2.5e17`, so this theorem records exactly why an
absolute-value estimate cannot close the major-arc route.
-/
theorem coeff_abs_le_energy (U : Set ℝ) (n : ℕ)
    (hU : U ⊆ unit) (hUm : MeasurableSet U) :
    |coeff U n| ≤ 117 * (H : ℝ) := by
  let f := fun t : ℝ => integrand n t
  let g := fun t : ℝ => ‖S I t‖ ^ 2 + ‖S J t‖ ^ 2 / 4
  have hf : IntegrableOn f unit :=
    (continuous_product I J n).integrableOn_Icc
  have hg : IntegrableOn g unit := by
    exact (((continuous_sum I).norm.pow 2).add
      (((continuous_sum J).norm.pow 2).div_const 4)).integrableOn_Icc
  have hpos (t : ℝ) : 0 ≤ g t :=
    add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (by norm_num))
  have hpoint (t : ℝ) : ‖f t‖ ≤ g t := by
    have he : ‖e (-(n : ℝ) * t)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    dsimp [f, g, integrand]
    simp only [norm_mul, he, mul_one]
    exact prod_bound _ _
  have hmajor : (∫ t in unit, g t) ≤ 117 * (H : ℝ) := by
    have hi : ∀ p ∈ I, p ≤ H := fun _ h => (Finset.mem_Ioc.mp h).2
    have hj : ∀ p ∈ J, p ≤ C - H / 2 - 1 :=
      fun _ h => (Finset.mem_Icc.mp h).2
    apply (energy_product hi (by norm_num [H, C]) hj (by omega)).trans
    norm_num [C, H]
  calc
    |coeff U n| ≤ ‖∫ t in U, f t‖ := by
      exact Complex.abs_re_le_norm _
    _ ≤ ∫ t in U, ‖f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in U, g t := by
      apply setIntegral_mono_on ((hf.mono_set hU).norm)
        (hg.mono_set hU) hUm
      exact fun t _ => hpoint t
    _ ≤ ∫ t in unit, g t := by
      exact setIntegral_mono_set hg (Filter.Eventually.of_forall hpos)
        (Filter.Eventually.of_forall hU)
    _ ≤ 117 * (H : ℝ) := hmajor

theorem coeff_abs_le_energy_numeric (U : Set ℝ) (n : ℕ)
    (hU : U ⊆ unit) (hUm : MeasurableSet U) :
    |coeff U n| ≤ 117000000000000000000 := by
  have h := coeff_abs_le_energy U n hU hUm
  norm_num [H] at h ⊢
  exact h

end
end MixedCircle
