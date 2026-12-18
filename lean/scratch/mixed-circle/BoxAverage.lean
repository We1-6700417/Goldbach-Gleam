import Conjectures.Goldbach.ContinuousParseval
import MixedOrthogonality

open MeasureTheory Finset
namespace MixedCircle
noncomputable section

def outside := unit \ arcs 105
def width : ℕ := 15000000000000000
def step (t : ℝ) := e (-2*t)
def box (t : ℝ) : ℂ := (∑ j ∈ range width, step t ^ j) / (width : ℂ)
def smooth (k n : ℕ) : ℝ := (∫ t in outside, integrand n t * box t ^ k).re

theorem outside_meas : MeasurableSet outside :=
  measurableSet_Icc.diff (arcs_measurable _)

theorem outside_dist {t : ℝ} (ht : t ∈ outside) (a : ℤ) :
    105 / (H : ℝ) ≤ |(-2*t) - a| := by
  obtain ⟨⟨ht0,ht1⟩, hn⟩ := ht
  have h₀ : 105 / (H : ℝ) < |t - (0 : ℝ)/1| :=
    lt_of_not_ge fun h => hn ⟨⟨ht0,ht1⟩,1,by decide,0,by decide,by decide,by simpa using h⟩
  have h₁ : 105 / (H : ℝ) < |t - (1 : ℝ)/1| :=
    lt_of_not_ge fun h => hn ⟨⟨ht0,ht1⟩,1,by decide,1,by decide,by decide,by simpa using h⟩
  have h₂ : 105 / (2*(H : ℝ)) < |t - (1 : ℝ)/2| :=
    lt_of_not_ge fun h => hn ⟨⟨ht0,ht1⟩,2,by decide,1,by decide,by decide,by simpa using h⟩
  norm_num [H, abs_of_nonpos (sub_nonpos.mpr ht1), abs_of_nonneg ht0] at h₀ h₁ h₂ ⊢
  by_cases ha : a ≤ -2
  · have h : (a : ℝ) ≤ -2 := by exact_mod_cast ha
    linarith [le_abs_self (-(2*t) - a)]
  by_cases hb : 0 ≤ a
  · have h : 0 ≤ (a : ℝ) := by exact_mod_cast hb
    linarith [neg_le_abs (-(2*t) - a)]
  have : a = -1 := by omega
  subst a
  norm_num
  rcases lt_abs.mp h₂ with h|h <;> linarith [le_abs_self (-(2*t) + 1), neg_le_abs (-(2*t) + 1)]

theorem step_chord (t : ℝ) (ht : t ∈ outside) :
    420 / (H : ℝ) ≤ ‖step t - 1‖ := by
  let x : ℝ := -2*t
  let z := x - (round x : ℝ)
  have hz : |z| ≤ 1/2 := abs_sub_round x
  have hd : 105 / (H : ℝ) ≤ |z| := outside_dist ht (round x)
  have he : e (round x : ℝ) = 1 := by
    unfold e
    convert Complex.exp_int_mul_two_pi_mul_I (round x) using 2
    push_cast
    ring
  have heq : step t = e z := by
    calc
      step t = e (z + (round x : ℝ)) := by rw [show z + _ = x by exact sub_add_cancel _ _]; rfl
      _ = e z := by rw [e_add, he, mul_one]
  rw [heq, e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2 * Real.pi * z / 2 = Real.pi * z by ring, Real.norm_eq_abs, abs_mul]
  have hp := Real.pi_pos
  have hs := Real.mul_abs_le_abs_sin (x := Real.pi*z) (by
    rw [abs_mul,abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_left hz hp.le])
  rw [abs_mul,abs_of_pos hp, show 2 / Real.pi * (Real.pi * |z|) = 2 * |z| by field_simp] at hs
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
  norm_num [H] at hd ⊢
  linarith

theorem box_norm (t : ℝ) (ht : t ∈ outside) : ‖box t‖ ≤ 1/3 := by
  have hc := step_chord t ht
  have hu : ‖step t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h : ‖∑ j ∈ range width, step t ^ j‖ * ‖step t - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    exact (norm_sub_le _ _).trans (by rw [norm_pow, hu, one_pow, norm_one]; norm_num)
  have hb := (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans h
  rw [box, norm_div, Complex.norm_natCast]
  norm_num [H, width] at hb ⊢
  linarith

theorem continuous_box : Continuous box := by
  have hc (m : ℕ) : Continuous (fun t => (∑ j ∈ range m, step t ^ j) / (m : ℂ)) := by
    unfold step e
    fun_prop
  exact hc width
theorem continuous_sum (W : Finset ℕ) : Continuous (S W) := by unfold S e; fun_prop

theorem energy (W : Finset ℕ) (N : ℕ) (hW : ∀ p ∈ W, p ≤ N) (hN : N ≤ C) :
    (∫ t in unit, ‖S W t‖^2) ≤ 62 * (N : ℝ) := by
  let A := W.filter Nat.Prime
  let w (k : ℕ) : ℝ := if k ∈ A then Real.log k else 0
  have hsub : A ⊆ range (N+1) := fun p hp =>
    mem_range.mpr (Nat.lt_succ_of_le (hW p (mem_filter.mp hp).1))
  have hs (t : ℝ) : S W t = ∑ k ∈ range (N+1), (w k : ℂ) * e (k*t) := by
    rw [← sum_subset hsub (f := fun k : ℕ => (w k : ℂ) * e (k*t))
        (by intro k _ hk; simp [w,hk])]
    exact sum_congr rfl fun k hk => by simp [w,hk]
  have hpv := Conjectures.Goldbach.ContinuousParseval N w
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hpv
  have heq : (∫ t in unit, ‖S W t‖^2) = ∑ k ∈ range (N+1), (w k)^2 := by
    simp_rw [hs]
    exact hpv
  rw [heq, ← sum_subset hsub (f := fun k => (w k)^2) (by intro k _ hk; simp [w,hk])]
  have hlog : Real.log 4 ≤ 7/5 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have htotal : (∑ p ∈ A, Real.log (p : ℝ)) ≤ (7/5) * (N : ℝ) := by
    calc
      _ ≤ Chebyshev.theta N := by
        rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hW p (mem_filter.mp hp).1⟩,
            (mem_filter.mp hp).2⟩
        · intro p hp _
          exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
      _ ≤ _ := (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ k ∈ A, 44 * Real.log (k : ℝ) := by
      apply sum_le_sum
      intro k hk
      have h1 : (1:ℝ) ≤ k := by exact_mod_cast (mem_filter.mp hk).2.one_le
      have h2 : (k:ℝ) ≤ (2:ℝ)^62 := by
        exact_mod_cast (hW k (mem_filter.mp hk).1).trans (hN.trans (by norm_num [C]))
      have hl := Real.log_le_log (by linarith : (0:ℝ) < k) h2
      rw [Real.log_pow] at hl
      have h3 : Real.log k ≤ 44 := by norm_num at hl; linarith [Real.log_two_lt_d9]
      simp only [w, ite_eq_left hk, pow_two]
      exact mul_le_mul_of_nonneg_right h3 (Real.log_nonneg h1)
    _ ≤ _ := by rw [← mul_sum]; linarith [Nat.cast_nonneg (α := ℝ) N]

theorem outside_sub : outside ⊆ unit := fun _ ht => ht.1

theorem prod_bound (a b : ℝ) : a*b ≤ a^2 + b^2/4 := by
  nlinarith [sq_nonneg (2*a-b)]

theorem continuous_wave (n k : ℕ) :
    Continuous (fun t => integrand n t * box t ^ k) := by
  have hc (A B : Finset ℕ) : Continuous (fun t => S A t * S B t * e (-(n : ℝ)*t)) := by
    unfold S e
    fun_prop
  exact (hc I J).mul (continuous_box.pow k)

theorem energy_product {A B : Finset ℕ} {X Y : ℕ}
    (hA : ∀ p ∈ A, p ≤ X) (hX : X ≤ C) (hB : ∀ p ∈ B, p ≤ Y) (hY : Y ≤ C) :
    (∫ t in unit, ‖S A t‖^2 + ‖S B t‖^2 / 4) ≤
      62 * (X : ℝ) + 62 * (Y : ℝ) / 4 := by
  have ha : IntegrableOn (fun t => ‖S A t‖^2) unit :=
    ((continuous_sum A).norm.pow 2).integrableOn_Icc
  have hb : IntegrableOn (fun t => ‖S B t‖^2 / 4) unit :=
    (((continuous_sum B).norm.pow 2).div_const 4).integrableOn_Icc
  rw [integral_add ha hb, integral_div]
  exact add_le_add (energy _ _ hA hX) (div_le_div_of_nonneg_right (energy _ _ hB hY) (by norm_num))

theorem smooth_bound (k n : ℕ) :
    |smooth k n| ≤ (117 * (H : ℝ)) * (1/3)^k := by
  let f := fun t => integrand n t * box t ^ k
  let g := fun t => ‖S I t‖^2 + ‖S J t‖^2 / 4
  have hf : IntegrableOn f outside :=
    (show IntegrableOn f unit from (continuous_wave n k).integrableOn_Icc).mono_set outside_sub
  have hg : IntegrableOn g unit :=
    (((continuous_sum I).norm.pow 2).add
        (((continuous_sum J).norm.pow 2).div_const 4)).integrableOn_Icc
  have hpos (t : ℝ) : 0 ≤ g t := add_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (by norm_num))
  have hp : (∫ t in unit, g t) ≤ 117 * (H : ℝ) := by
    have hi : ∀ p ∈ I, p ≤ H := fun _ h => (mem_Ioc.mp h).2
    have hj : ∀ p ∈ J, p ≤ C-H/2-1 := fun _ h => (mem_Icc.mp h).2
    apply (energy_product hi (by norm_num [H,C]) hj (by omega)).trans
    norm_num [C,H]
  calc
    _ ≤ ‖∫ t in outside, f t‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ t in outside, ‖f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in outside, g t * (1/3)^k := by
      apply setIntegral_mono_on hf.norm ((hg.mono_set outside_sub).mul_const _) outside_meas
      intro t ht
      have he : ‖e (-(n : ℝ)*t)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      dsimp only [f, integrand, g]
      rw [norm_mul, norm_mul, norm_mul, he, mul_one, norm_pow]
      exact mul_le_mul (prod_bound _ _) (pow_le_pow_left₀ (norm_nonneg _) (box_norm t ht) k)
        (by positivity) (hpos t)
    _ = (∫ t in outside, g t) * (1/3)^k := integral_mul_const _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (setIntegral_mono_set hg (Filter.Eventually.of_forall hpos)
        (Filter.Eventually.of_forall fun _ ht => outside_sub ht)).trans hp

theorem e_nat_scale (j : ℕ) (x : ℝ) : e ((j : ℝ)*x) = (e x)^j := by
  induction j with
  | zero => simp [e]
  | succ j ih => rw [Nat.cast_succ, add_mul, one_mul, e_add, ih, pow_succ]

theorem translate (n j : ℕ) (t : ℝ) :
    integrand (n+2*j) t = integrand n t * step t ^ j := by
  have h : -((n+2*j : ℕ) : ℝ)*t = -(n : ℝ)*t + j*(-2*t) := by push_cast; ring
  unfold integrand step
  rw [h, e_add, e_nat_scale, mul_assoc (S I t * S J t)]

theorem smooth_succ (k n : ℕ) :
    smooth (k+1) n = (∑ j ∈ range width, smooth k (n+2*j)) / (width : ℝ) := by
  let F := fun (j : ℕ) (t : ℝ) => integrand (n+2*j) t * box t ^ k
  have hi (j : ℕ) (_ : j ∈ range width) : IntegrableOn (F j) outside :=
    (show IntegrableOn (F j) unit from (continuous_wave (n+2*j) k).integrableOn_Icc).mono_set outside_sub
  have he (t : ℝ) : integrand n t * box t ^ (k+1) =
      (∑ j ∈ range width, F j t) / (width : ℂ) := by
    rw [pow_succ, ← mul_assoc]
    conv => lhs; rhs; unfold box
    rw [← mul_div_assoc, mul_sum]
    refine congrArg (fun z : ℂ => z / (width : ℂ)) ?_
    refine sum_congr rfl fun j _ => ?_
    dsimp only [F]
    rw [translate, mul_right_comm]
  unfold smooth
  simp_rw [he]
  rw [integral_div, integral_finsetSum _ hi, Complex.div_natCast_re, Complex.re_sum]

theorem box_descent (k n : ℕ) (x : ℝ) (h : x ≤ smooth (k+1) n) :
    ∃ s ≤ k*(width-1), x ≤ smooth 1 (n+2*s) := by
  induction k generalizing n with
  | zero => exact ⟨0, by simp, by simpa using h⟩
  | succ k ih =>
    rw [smooth_succ] at h
    have hw : (0:ℝ) < width := by norm_num [width]
    have hs : ∑ _j ∈ range width, x ≤ ∑ j ∈ range width, smooth (k+1) (n+2*j) := by
      rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
      exact (le_div_iff₀ hw).mp h
    obtain ⟨j,hj,hj'⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (by decide : width ≠ 0)) hs
    obtain ⟨s,hs,hval⟩ := ih (n+2*j) hj'
    refine ⟨j+s, ?_, ?_⟩
    · have := mem_range.mp hj
      rw [Nat.succ_mul]
      omega
    · rw [show n+2*(j+s) = n+2*j+2*s by omega]
      exact hval

open scoped Classical in
theorem count_above (m : ℕ) (f : ℕ → ℝ) (a b : ℝ) (hf : ∀ j, f j ≤ b) :
    (∑ j ∈ range m, f j) ≤ m * a +
      (((range m).filter fun j => a < f j).card : ℝ) * (b-a) := by
  calc
    _ ≤ ∑ j ∈ range m, (a + if a < f j then b-a else 0) := by
      refine sum_le_sum fun j _ => ?_
      split <;> linarith [hf j]
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_filter, sum_const,
        nsmul_eq_mul]

open scoped Classical in
theorem count_from_average (n : ℕ) (h : -(18/1000)*(H : ℝ) ≤ smooth 1 n) :
    29600000000000 ≤ ((range width).filter fun j =>
      -(H : ℝ)/4 < smooth 0 (n+2*j)).card := by
  have hu (j : ℕ) : smooth 0 (n+2*j) ≤ 117*(H : ℝ) := by
    simpa only [pow_zero, mul_one] using
      (le_abs_self _).trans (smooth_bound 0 (n+2*j))
  have hw : (0:ℝ) < width := by norm_num [width]
  rw [show (1 : ℕ) = 0+1 by rfl, smooth_succ, le_div_iff₀ hw] at h
  have hc := h.trans (count_above width (fun j => smooth 0 (n+2*j)) (-(H : ℝ)/4) _ hu)
  generalize (((range width).filter fun j => -(H : ℝ)/4 < smooth 0 (n+2*j)).card) = r at hc ⊢
  suffices (29600000000000 : ℝ) ≤ r by exact_mod_cast this
  norm_num [H, width] at hc
  linarith

open scoped Classical in
theorem many_smooth (n : ℕ) :
    ∃ s ≤ 7*(width-1), 29600000000000 ≤ ((range width).filter fun j =>
      -(H : ℝ)/4 < smooth 0 (n+2*s+2*j)).card := by
  have h : -(18/1000)*(H : ℝ) ≤ smooth 8 n := by
    apply le_trans _ (abs_le.mp (smooth_bound 8 n)).1
    norm_num [H]
  obtain ⟨s,hs,hval⟩ := box_descent 7 n _ h
  exact ⟨s, hs, count_from_average _ hval⟩

end
end MixedCircle
