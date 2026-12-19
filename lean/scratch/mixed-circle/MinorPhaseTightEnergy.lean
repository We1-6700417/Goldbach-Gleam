import EnergyWindowTight
import MinorPhaseParameter

open MeasureTheory Finset
namespace MixedCircle
noncomputable section

theorem integrand_norm_integral_bound_tight_energy (n : ℕ) :
    (∫ t in outside, ‖integrand n t‖) ≤ 40 * (H : ℝ) := by
  let f := fun t : ℝ => integrand n t
  let g := fun t : ℝ => ‖S I t‖ ^ 2 + ‖S J t‖ ^ 2 / 4
  have hf : IntegrableOn f outside :=
    (continuous_product I J n).integrableOn_Icc.mono_set outside_sub
  have hg : IntegrableOn g unit :=
    (((continuous_sum I).norm.pow 2).add
      (((continuous_sum J).norm.pow 2).div_const 4)).integrableOn_Icc
  have hpos (t : ℝ) : 0 ≤ g t :=
    add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (by norm_num))
  have hpoint (t : ℝ) : ‖f t‖ ≤ g t := by
    have he : ‖e (-(n : ℝ) * t)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    dsimp [f, g, integrand]
    simp only [norm_mul, he, mul_one]
    exact prod_bound _ _
  have htotal : (∫ t in unit, g t) ≤ 40 * (H : ℝ) := by
    dsimp [g]
    have hI : IntegrableOn (fun t => ‖S I t‖ ^ 2) unit :=
      ((continuous_sum I).norm.pow 2).integrableOn_Icc
    have hJ : IntegrableOn (fun t => ‖S J t‖ ^ 2 / 4) unit :=
      (((continuous_sum J).norm.pow 2).div_const 4).integrableOn_Icc
    rw [integral_add hI hJ, integral_div]
    calc
      (∫ t in unit, ‖S I t‖ ^ 2) + (∫ t in unit, ‖S J t‖ ^ 2) / 4 ≤
          26 * (H : ℝ) + (54 * (H : ℝ)) / 4 :=
        add_le_add energy_I_tight
          (div_le_div_of_nonneg_right energy_J_tight (by norm_num))
      _ ≤ 40 * (H : ℝ) := by norm_num [H]
  calc
    (∫ t in outside, ‖integrand n t‖) ≤ ∫ t in outside, g t := by
      apply setIntegral_mono_on hf.norm (hg.mono_set outside_sub) outside_meas
      exact fun t _ => hpoint t
    _ ≤ ∫ t in unit, g t :=
      setIntegral_mono_set hg (Filter.Eventually.of_forall hpos)
        (Filter.Eventually.of_forall outside_sub)
    _ ≤ 40 * (H : ℝ) := htotal

theorem phase_budget_tight_energy (n q : ℕ) :
    (∫ t in outside, ‖integrand n t‖ * ‖step t ^ q - 1‖) ≤
      80 * (H : ℝ) := by
  have hK := integrand_norm_integral_bound_tight_energy n
  have h := phase_budget_of_uniform_phase n q hK
  nlinarith

theorem tight_phase_gap_still_exceeds_target :
    (H : ℝ) / 4 < 80 * (H : ℝ) := by
  norm_num [H]

#print axioms phase_budget_tight_energy

end
end MixedCircle
