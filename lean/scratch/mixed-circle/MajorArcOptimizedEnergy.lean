import EnergyWindowTight
import PairBudgetGeneral

open MeasureTheory
namespace MixedCircle
noncomputable section

private theorem weighted_product_bound (x y : ℝ) :
    x * y ≤ (3 / 4 : ℝ) * x ^ 2 + (1 / 3 : ℝ) * y ^ 2 := by
  nlinarith [sq_nonneg (3 * x - 2 * y)]

/- The weighted AM--GM choice 3/4 and 1/3 improves the generic 40 H
   energy bound to 75 H / 2. -/
theorem coeff_abs_le_75half_energy (U : Set ℝ) (n : ℕ)
    (hU : U ⊆ unit) (hUm : MeasurableSet U) :
    |coeff U n| ≤ (75 / 2 : ℝ) * (H : ℝ) := by
  let f := fun t : ℝ => integrand n t
  let g := fun t : ℝ => (3 / 4 : ℝ) * ‖S I t‖ ^ 2 +
      (1 / 3 : ℝ) * ‖S J t‖ ^ 2
  have hf : IntegrableOn f unit := (continuous_product I J n).integrableOn_Icc
  have hg : IntegrableOn g unit := by
    have hci : Continuous (fun t : ℝ => (3 / 4 : ℝ) * ‖S I t‖ ^ 2) :=
      continuous_const.mul ((continuous_sum I).norm.pow 2)
    have hcj : Continuous (fun t : ℝ => (1 / 3 : ℝ) * ‖S J t‖ ^ 2) :=
      continuous_const.mul ((continuous_sum J).norm.pow 2)
    exact (hci.add hcj).integrableOn_Icc
  have hpos (t : ℝ) : 0 ≤ g t := by
    exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _))
  have hpoint (t : ℝ) : ‖f t‖ ≤ g t := by
    have he : ‖e (-(n : ℝ) * t)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    dsimp [f, g, integrand]
    simp only [norm_mul, he, mul_one]
    exact (weighted_product_bound ‖S I t‖ ‖S J t‖)
  have hmajor : (∫ t in unit, g t) ≤ (75 / 2 : ℝ) * (H : ℝ) := by
    dsimp [g]
    have hI : IntegrableOn (fun t => ‖S I t‖ ^ 2) unit :=
      ((continuous_sum I).norm.pow 2).integrableOn_Icc
    have hJ : IntegrableOn (fun t => ‖S J t‖ ^ 2) unit :=
      ((continuous_sum J).norm.pow 2).integrableOn_Icc
    rw [integral_add (hI.const_mul _) (hJ.const_mul _)]
    rw [integral_const_mul, integral_const_mul]
    calc
      (3 / 4 : ℝ) * (∫ t in unit, ‖S I t‖ ^ 2) +
          (1 / 3 : ℝ) * (∫ t in unit, ‖S J t‖ ^ 2) ≤
          (3 / 4 : ℝ) * (26 * (H : ℝ)) +
            (1 / 3 : ℝ) * (54 * (H : ℝ)) := by
        gcongr
        · exact energy_I_tight
        · exact energy_J_tight
      _ = (75 / 2 : ℝ) * (H : ℝ) := by ring
  calc
    |coeff U n| ≤ ‖∫ t in U, f t‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ t in U, ‖f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in U, g t := by
      apply setIntegral_mono_on ((hf.mono_set hU).norm) (hg.mono_set hU) hUm
      exact fun t _ => hpoint t
    _ ≤ ∫ t in unit, g t :=
      setIntegral_mono_set hg (Filter.Eventually.of_forall hpos)
        (Filter.Eventually.of_forall hU)
    _ ≤ (75 / 2 : ℝ) * (H : ℝ) := hmajor

theorem major_arc_coeff_lt_38H {n : ℕ} :
    coeff (arcs 105) n < 38 * (H : ℝ) := by
  have h := coeff_abs_le_75half_energy (arcs 105) n
    (arcs_sub 105) (arcs_measurable 105)
  have hle : coeff (arcs 105) n ≤ (75 / 2 : ℝ) * (H : ℝ) :=
    (le_abs_self (coeff (arcs 105) n)).trans h
  have hgap : (75 / 2 : ℝ) * (H : ℝ) < 38 * (H : ℝ) := by
    norm_num [H]
  exact hle.trans_lt hgap

theorem signed_of_energy75half_and_pairs {n : ℕ}
    (hn : n ∈ Finset.Icc L C)
    (hpair : (21731871876942916 : ℝ) ≤ ((pairs n).card : ℝ)) :
    -(H : ℝ) / 4 <
      coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n := by
  apply signed_of_joint_budget hn
    (A := 38 * (H : ℝ))
    (P := (21731871876942916 : ℝ))
    (major_arc_coeff_lt_38H (n := n)) hpair
  norm_num [H]

theorem energy75half_pair_threshold_check :
    (38 * (H : ℝ) - (H : ℝ) / 4) <
      (1737.08 : ℝ) * (21731871876942916 : ℝ) := by
  norm_num [H]

#print axioms coeff_abs_le_75half_energy
#print axioms signed_of_energy75half_and_pairs

end
end MixedCircle
