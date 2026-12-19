import SignedDensity

open Finset
namespace MixedCircle.Density
noncomputable section

/-- A positive weighted surplus forces successes in the very same set. -/
theorem weighted_successes {T : Finset ℕ} (ht : T ⊆ Icc L C)
    (w : ℕ → ℝ) (hw : ∀ n ∈ T, 0 ≤ w n) (U : ℝ)
    (hu : ∀ n ∈ T, w n * (mass n - coeff (arcs 105) n + (H:ℝ)/4) ≤ U) :
    (∑ n ∈ T, w n * (mass n - coeff (arcs 105) n + (H:ℝ)/4)) ≤
      ((@Finset.filter ℕ good (Classical.decPred _) T).card : ℝ) * U := by
  classical
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun n hn => ?_
  split
  · exact hu n hn
  · rename_i h
    have hbad := le_of_not_gt ((signed_iff (ht hn)).not.mp h)
    apply mul_nonpos_of_nonneg_of_nonpos (hw n hn)
    linarith only [hbad]

theorem short_signed_count {T : Finset ℕ} (ht : T ⊆ Icc L C)
    (w : ℕ → ℝ) (hw : ∀ n ∈ T, w n ∈ Set.Icc (0:ℝ) (2/1100000))
    (hub : ∀ n ∈ T, mass n - coeff (arcs 105) n ≤ 26 * (H:ℝ))
    (hl : 1.4449 * (H:ℝ) ≤ ∑ n ∈ T, w n * mass n)
    (hma : (∑ n ∈ T, w n * coeff (arcs 105) n) ≤
      (1.0058 * (∑ n ∈ T, w n) + 0.0017) * (H:ℝ))
    (hwt : (∑ n ∈ T, w n) ≤ 1.846) :
    981 ≤ (@Finset.filter ℕ good (Classical.decPred _) T).card := by
  let U : ℝ := (2/1100000) * (26.25 * H)
  have hbound (n : ℕ) (hn : n ∈ T) :
      w n * (mass n - coeff (arcs 105) n + (H:ℝ)/4) ≤ U := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (hw n hn).1)
      (mul_le_mul_of_nonneg_right (hw n hn).2 (by positivity : 0 ≤ 26.25 * (H:ℝ)))
    linarith only [hub n hn]
  have hc := weighted_successes ht w (fun n hn => (hw n hn).1) U hbound
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul] at hc
  have aux (s m a y : ℝ) (k : ℕ) (hy : 0 < y)
      (hs : s ≤ 1.846) (hm : 1.4449*y ≤ m)
      (ha : a ≤ (1.0058*s+0.0017)*y)
      (hc' : m-a+s*(y/4) ≤ k * ((2/1100000)*(26.25*y))) : 981 ≤ k := by
    by_contra! h
    have hk : (k:ℝ) ≤ 980 := by exact_mod_cast (show k ≤ 980 by omega)
    linarith only [mul_le_mul_of_nonneg_right hk hy.le, mul_le_mul_of_nonneg_right hs hy.le,
      hy,hm,ha,hc']
  exact aux _ _ _ (H:ℝ) _ (by unfold H; norm_num) hwt hl hma hc

theorem sample_cap {x : ℝ} (hx : 0 ≤ x)
    (h : x^2 ≤ (0.50001 * (H:ℝ)) * ((43*480/2310) * 61000000^2)) :
    2*x < 0.258 * (H:ℝ) := by
  unfold H at *
  push_cast at *
  nlinarith

#print axioms weighted_successes
#print axioms short_signed_count
#print axioms sample_cap
end
end MixedCircle.Density
