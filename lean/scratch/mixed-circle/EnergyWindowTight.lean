import BoxAverage
import ChebyshevThirty

open MeasureTheory Finset
namespace MixedCircle
noncomputable section

/- Exact Parseval energy for a finite prime window.  Keeping this separate
from `energy` allows the window length and the theta increment to be used
instead of the coarse bound `62 * N`. -/
theorem energy_eq_prime_log_sq (W : Finset ℕ) (N : ℕ)
    (hW : ∀ p ∈ W, p ≤ N) :
    (∫ t in unit, ‖S W t‖^2) =
      ∑ p ∈ W.filter Nat.Prime, (Real.log (p : ℝ))^2 := by
  let A := W.filter Nat.Prime
  let w (k : ℕ) : ℝ := if k ∈ A then Real.log k else 0
  have hsub : A ⊆ range (N + 1) := fun p hp =>
    mem_range.mpr (Nat.lt_succ_of_le (hW p (mem_filter.mp hp).1))
  have hs (t : ℝ) : S W t =
      ∑ k ∈ range (N + 1), (w k : ℂ) * e (k * t) := by
    rw [← sum_subset hsub (f := fun k : ℕ => (w k : ℂ) * e (k * t))
      (by intro k _ hk; simp [w, hk])]
    exact sum_congr rfl fun k hk => by simp [w, hk]
  have hpv := Conjectures.Goldbach.ContinuousParseval N w
  rw [intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc] at hpv
  have heq : (∫ t in unit, ‖S W t‖^2) =
      ∑ k ∈ range (N + 1), (w k)^2 := by
    simp_rw [hs]
    exact hpv
  rw [heq, ← sum_subset hsub (f := fun k : ℕ => (w k)^2)
    (by intro k _ hk; simp [w, hk])]
  apply sum_congr rfl
  intro p hp
  simp [w, A, mem_filter.mp hp]

theorem log_sum_prime_Icc (A B : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ (Icc A B).filter Nat.Prime, Real.log (p : ℝ) =
      Chebyshev.theta (B : ℝ) - Chebyshev.theta ((A - 1 : ℕ) : ℝ) := by
  have hsub : (Ioc 0 (A - 1)).filter Nat.Prime ⊆
      (Ioc 0 B).filter Nat.Prime := by
    intro p hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hp).1).1,
      (mem_Ioc.mp (mem_filter.mp hp).1).2.trans (by omega)⟩,
      (mem_filter.mp hp).2⟩
  have hs : (Ioc 0 B).filter Nat.Prime \
      (Ioc 0 (A - 1)).filter Nat.Prime =
      (Icc A B).filter Nat.Prime := by
    ext p
    simp only [mem_sdiff, mem_filter, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨⟨⟨hp0, hpB⟩, hpp⟩, hnot⟩
      have hAp : A ≤ p := by
        by_contra h
        apply hnot
        exact ⟨⟨hp0, by omega⟩, hpp⟩
      exact ⟨⟨hAp, hpB⟩, hpp⟩
    · rintro ⟨⟨hAp, hpB⟩, hpp⟩
      refine ⟨⟨⟨by omega, hpB⟩, hpp⟩, ?_⟩
      intro hp
      omega
  unfold Chebyshev.theta
  rw [Nat.floor_natCast, Nat.floor_natCast, ← sum_sdiff_eq_sub hsub, hs]

private theorem theta_window_upper_I :
    Chebyshev.theta (H : ℝ) - Chebyshev.theta ((H / 2 : ℕ) : ℝ) ≤
      (617 / 1000 : ℝ) * H := by
  have hN := (Thirty.psi_thirty_bounds (H / 2) (by norm_num [H]) (by norm_num [H, C])).1
  have hM := Thirty.psi_upper H (by norm_num [H, C])
  have hψθ := Chebyshev.psi_sub_theta_le (x := ((H / 2 : ℕ) : ℝ))
    (by norm_num [H])
  have hsN : Real.sqrt (H : ℝ) ≤ 1000000000 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num [H]
  have hsM : Real.sqrt ((H / 2 : ℕ) : ℝ) ≤ 1000000000 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num [H]
  have hlM : Real.log ((H / 2 : ℕ) : ℝ) ≤ 43 := by
    have hpos : (0 : ℝ) < (H / 2 : ℕ) := by norm_num [H]
    exact (Real.log_le_log hpos (by norm_num [H, C])).trans Thirty.log_C
  have hupper : Chebyshev.theta (H : ℝ) ≤
      1.07685 * H + 1000 * Real.sqrt H :=
    (Chebyshev.theta_le_psi _).trans (Thirty.psi_upper H (by norm_num [H, C]))
  have hlower : 0.92129 * (H / 2 : ℕ) - 220 -
      2 * Real.sqrt ((H / 2 : ℕ) : ℝ) * Real.log ((H / 2 : ℕ) : ℝ) ≤
      Chebyshev.theta ((H / 2 : ℕ) : ℝ) := by
    linarith
  have hprod : Real.sqrt ((H / 2 : ℕ) : ℝ) * Real.log ((H / 2 : ℕ) : ℝ) ≤
      (1000000000 : ℝ) * 43 := by
    exact mul_le_mul hsM hlM (Real.log_nonneg (by norm_num [H])) (by positivity)
  norm_num [H] at hN hM hupper hlower hsN hsM hlM ⊢
  norm_num [H] at hprod
  nlinarith

private theorem theta_window_upper_J :
    Chebyshev.theta ((C - H / 2 - 1 : ℕ) : ℝ) -
        Chebyshev.theta ((L - H - 1 : ℕ) : ℝ) ≤
      (1239 / 1000 : ℝ) * H := by
  let M : ℕ := L - H - 1
  let N : ℕ := C - H / 2 - 1
  have hM30 : 30 ≤ M := by norm_num [M, L, H]
  have hMN : M ≤ N := by norm_num [M, N, L, H, C]
  have hNC : N ≤ C := by norm_num [N, H, C]
  have hMC : M ≤ C := hMN.trans hNC
  have hψM := (Thirty.psi_thirty_bounds M hM30 hMC).1
  have hψN := Thirty.psi_upper N hNC
  have hψθ := Chebyshev.psi_sub_theta_le (x := (M : ℝ))
    (by exact_mod_cast (show 1 ≤ M by omega))
  have hsM : Real.sqrt (M : ℝ) ≤ 2000000000 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num [M, L, H]
  have hsN : Real.sqrt (N : ℝ) ≤ 2000000000 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num [N, C, H]
  have hlM : Real.log (M : ℝ) ≤ 43 := by
    have hpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    exact (Real.log_le_log hpos (by exact_mod_cast hMC)).trans Thirty.log_C
  have hupper : Chebyshev.theta (N : ℝ) ≤
      1.07685 * N + 1000 * Real.sqrt N :=
    (Chebyshev.theta_le_psi _).trans (Thirty.psi_upper N hNC)
  have hlower : 0.92129 * M - 220 -
      2 * Real.sqrt (M : ℝ) * Real.log M ≤ Chebyshev.theta (M : ℝ) := by
    linarith
  have hprod : Real.sqrt (M : ℝ) * Real.log M ≤
      (2000000000 : ℝ) * 43 := by
    exact mul_le_mul hsM hlM (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega)))
      (by positivity)
  norm_num [M, N, L, H, C] at hψM hψN hψθ hsM hsN hlM hupper hlower ⊢
  norm_num [M, N, L, H, C] at hprod
  nlinarith

set_option maxRecDepth 100000 in
theorem energy_I_tight :
    (∫ t in unit, ‖S I t‖^2) ≤ 26 * (H : ℝ) := by
  have heq := energy_eq_prime_log_sq I H (by intro p hp; exact (mem_Ioc.mp hp).2)
  have hsum := log_sum_prime_Icc (H / 2 + 1) H (by norm_num [H]) (by norm_num [H])
  have htheta := theta_window_upper_I
  have hlog : Real.log (H : ℝ) ≤ 42 := by
    have hl : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
      rw [show (10 : ℝ) = 2 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
    unfold H
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hterm : ∀ p ∈ I.filter Nat.Prime,
      (Real.log (p : ℝ))^2 ≤ Real.log (H : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_le
    have hpl : Real.log (p : ℝ) ≤ Real.log (H : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2)
    nlinarith [Real.log_nonneg hp1]
  rw [heq]
  calc
    _ ≤ ∑ p ∈ I.filter Nat.Prime, Real.log (H : ℝ) * Real.log (p : ℝ) :=
      sum_le_sum (fun p hp => hterm p hp)
    _ = Real.log (H : ℝ) * (Chebyshev.theta (H : ℝ) -
        Chebyshev.theta ((H / 2 : ℕ) : ℝ)) := by
      rw [← Finset.mul_sum]
      change Real.log (H : ℝ) *
        (∑ p ∈ (Icc (H / 2 + 1) H).filter Nat.Prime, Real.log (p : ℝ)) = _
      rw [hsum]
      norm_num [Nat.add_sub_cancel]
    _ ≤ 26 * (H : ℝ) := by
      have hlog0 : 0 ≤ Real.log (H : ℝ) :=
        Real.log_nonneg (by norm_num [H])
      have h₁ := mul_le_mul_of_nonneg_left htheta hlog0
      have h₂ := mul_le_mul_of_nonneg_right hlog
        (by positivity : (0 : ℝ) ≤ (617 / 1000 : ℝ) * H)
      calc
        Real.log (H : ℝ) * (Chebyshev.theta (H : ℝ) -
            Chebyshev.theta ((H / 2 : ℕ) : ℝ)) ≤
            Real.log (H : ℝ) * ((617 / 1000 : ℝ) * H) := h₁
        _ ≤ 42 * ((617 / 1000 : ℝ) * H) := h₂
        _ ≤ 26 * (H : ℝ) := by norm_num [H]

theorem energy_J_tight :
    (∫ t in unit, ‖S J t‖^2) ≤ 54 * (H : ℝ) := by
  let M : ℕ := L - H
  let N : ℕ := C - H / 2 - 1
  have heq := energy_eq_prime_log_sq J N (by intro p hp; exact (mem_Icc.mp hp).2)
  have hsum := log_sum_prime_Icc M N (by norm_num [M, L, H]) (by norm_num [M, N, L, H, C])
  have htheta := theta_window_upper_J
  have hlog : Real.log (N : ℝ) ≤ 43 := by
    have hpos : (0 : ℝ) < N := by exact_mod_cast (by norm_num [N, C, H] : 0 < N)
    exact (Real.log_le_log hpos (by exact_mod_cast (by norm_num [N, C, H] : N ≤ C))).trans Thirty.log_C
  have hterm : ∀ p ∈ J.filter Nat.Prime,
      (Real.log (p : ℝ))^2 ≤ Real.log (N : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_le
    have hpl : Real.log (p : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).2)
    nlinarith [Real.log_nonneg hp1]
  rw [heq]
  calc
    _ ≤ ∑ p ∈ J.filter Nat.Prime, Real.log (N : ℝ) * Real.log (p : ℝ) :=
      sum_le_sum (fun p hp => hterm p hp)
    _ = Real.log (N : ℝ) * (Chebyshev.theta (N : ℝ) -
        Chebyshev.theta ((M - 1 : ℕ) : ℝ)) := by
      rw [← Finset.mul_sum]
      change Real.log (N : ℝ) *
        (∑ p ∈ (Icc M N).filter Nat.Prime, Real.log (p : ℝ)) = _
      rw [hsum]
    _ ≤ 54 * (H : ℝ) := by
      have hlog0 : 0 ≤ Real.log (N : ℝ) :=
        Real.log_nonneg (by norm_num [N, C, H])
      have h₁ := mul_le_mul_of_nonneg_left htheta hlog0
      have h₂ := mul_le_mul_of_nonneg_right hlog
        (by positivity : (0 : ℝ) ≤ (1239 / 1000 : ℝ) * H)
      calc
        Real.log (N : ℝ) * (Chebyshev.theta (N : ℝ) -
            Chebyshev.theta ((M - 1 : ℕ) : ℝ)) ≤
            Real.log (N : ℝ) * ((1239 / 1000 : ℝ) * H) := h₁
        _ ≤ 43 * ((1239 / 1000 : ℝ) * H) := h₂
        _ ≤ 54 * (H : ℝ) := by norm_num [H]

theorem coeff_abs_le_tight_energy (U : Set ℝ) (n : ℕ)
    (hU : U ⊆ unit) (hUm : MeasurableSet U) :
    |coeff U n| ≤ 40 * (H : ℝ) := by
  let f := fun t : ℝ => integrand n t
  let g := fun t => ‖S I t‖^2 + ‖S J t‖^2 / 4
  have hf : IntegrableOn f unit := (continuous_product I J n).integrableOn_Icc
  have hg : IntegrableOn g unit :=
    (((continuous_sum I).norm.pow 2).add
      (((continuous_sum J).norm.pow 2).div_const 4)).integrableOn_Icc
  have hpos (t : ℝ) : 0 ≤ g t := add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (by norm_num))
  have hpoint (t : ℝ) : ‖f t‖ ≤ g t := by
    have he : ‖e (-(n : ℝ) * t)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    dsimp [f, g, integrand]
    simp only [norm_mul, he, mul_one]
    exact prod_bound _ _
  have hmajor : (∫ t in unit, g t) ≤ 40 * (H : ℝ) := by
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
    |coeff U n| ≤ ‖∫ t in U, f t‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ t in U, ‖f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in U, g t := by
      apply setIntegral_mono_on ((hf.mono_set hU).norm) (hg.mono_set hU) hUm
      exact fun t _ => hpoint t
    _ ≤ ∫ t in unit, g t := setIntegral_mono_set hg (Filter.Eventually.of_forall hpos)
      (Filter.Eventually.of_forall hU)
    _ ≤ 40 * (H : ℝ) := hmajor

theorem complement_lower_tight (n : ℕ) :
    -(40 * (H : ℝ)) ≤ coeff (unit \ arcs 105) n := by
  have h := coeff_abs_le_tight_energy (unit \ arcs 105) n
    (by exact outside_sub) (measurableSet_Icc.diff (arcs_measurable 105))
  exact neg_le_of_abs_le h

theorem tight_bound_still_exceeds_target :
    (H : ℝ) / 4 < 40 * (H : ℝ) := by
  norm_num [H]

#print axioms coeff_abs_le_tight_energy

end
end MixedCircle
