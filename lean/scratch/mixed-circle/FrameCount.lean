import SignedDensity

open Finset
namespace MixedCircle.Density
noncomputable section

attribute [local irreducible] mass coeff pairs

/-- The cap on the weights need not be attained. Zero weights create
    no spurious success when passing to the unweighted predicate. -/
theorem weighted_moment_count {T : Finset ℕ} {k : ℕ} (hk : 1 ≤ k)
    (w v f : ℕ → ℝ) {b a M : ℝ} (ha : 0 < a)
    (hw : ∀ n ∈ T, 0 ≤ w n ∧ w n ≤ M)
    (hf : ∀ n ∈ T, 0 ≤ f n) (hv : ∀ n ∈ T, v n ≤ f n)
    (hl : b ≤ a * ∑ n ∈ T, w n * v n)
    (hu : (∑ n ∈ T, (a * (M * f n)) ^ k) < b) :
    b < ((T.filter fun n => 0 < v n).card : ℝ) := by
  let d := fun n => a * (w n * v n)
  have hp (n : ℕ) (hn : n ∈ T) : 0 ≤ a * (M * f n) :=
    mul_nonneg ha.le (mul_nonneg ((hw n hn).1.trans (hw n hn).2) (hf n hn))
  have hd (n : ℕ) (hn : n ∈ T) : d n ≤ a * (M * f n) :=
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hv n hn) (hw n hn).1).trans
      (mul_le_mul_of_nonneg_right (hw n hn).2 (hf n hn))) ha.le
  rw [mul_sum] at hl
  have hh := successes hk d (fun n => a * (M * f n)) hp hd hl hu
  refine lt_of_lt_of_le hh (Nat.cast_le.mpr (card_le_card ?_))
  intro n hn
  obtain ⟨h,hdn⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨h,?_⟩
  by_contra! hbad
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le
    (mul_nonpos_of_nonneg_of_nonpos (hw n h).1 hbad))) hdn

def joint (n : ℕ) : Prop :=
  340600000000001 ≤ (pairs n).card ∧
  -(0.222 : ℝ) * (H:ℝ) <
    coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n

private theorem quant {r m f : ℝ} {c : ℕ}
    (hm : r ≤ 1763.35 * c)
    (hf : 0.66 * (H:ℝ) ≤ f)
    (ha : m ≤ 0.91 * f + 0.222 * (H:ℝ))
    (hr : 0 < r - 0.91 * f) :
    340600000000001 ≤ c ∧ -(0.222 : ℝ) * (H:ℝ) < r - m := by
  constructor
  · by_contra! h
    have hc : (c : ℝ) ≤ 340600000000000 := by
      exact_mod_cast (show c ≤ 340600000000000 by omega)
    have hx : (H : ℝ) = 1000000000000000000 := by norm_num [H]
    linarith only [hx,hm,hf,hr,hc]
  · linarith only [ha,hr]

/-- Both conclusions hold at each of the very same indices. Here f is the
    finite singular product multiplied by H. -/
theorem joint_count {T : Finset ℕ} (ht : T ⊆ Icc L C)
    (w f : ℕ → ℝ) {a : ℝ} (ha : 0 < a)
    (hw : ∀ n ∈ T, 0 ≤ w n ∧ w n ≤ 2/1055000)
    (hf : ∀ n ∈ T, 0.66 * (H : ℝ) ≤ f n)
    (hma : ∀ n ∈ T, coeff (arcs 105) n ≤ 0.91 * f n + 0.222 * (H : ℝ))
    (hr : ∀ n ∈ T, mass n ≤ 5.67 * f n)
    (hl : 792 ≤ a * ∑ n ∈ T, w n * (mass n - 0.91 * f n))
    (hu : (∑ n ∈ T, (a * (2/1055000 * (4.76 * f n))) ^ 15) < 792) :
    793 ≤ (@Finset.filter ℕ joint (Classical.decPred _) T).card := by
  classical
  have hf' (n : ℕ) (hn : n ∈ T) : 0 ≤ f n :=
    le_trans (by positivity : 0 ≤ 0.66 * (H : ℝ)) (hf n hn)
  have aux (x y : ℝ) (h : x ≤ 5.67 * y) : x - 0.91 * y ≤ 4.76 * y := by linarith
  have hh := weighted_moment_count (by decide : 1 ≤ 15) w
    (fun n => mass n - 0.91 * f n) (fun n => 4.76 * f n) ha hw
    (fun n hn => mul_nonneg (by norm_num) (hf' n hn))
    (fun n hn => aux _ _ (hr n hn)) hl hu
  have hc : (792:ℝ) < ((T.filter joint).card : ℝ) := by
    refine lt_of_lt_of_le hh (Nat.cast_le.mpr (card_le_card ?_))
    intro n hn
    obtain ⟨h,hv⟩ := mem_filter.mp hn
    change 0 < mass n - 0.91 * f n at hv
    have hq := @quant (mass n) (coeff (arcs 105) n) (f n) (pairs n).card
      (count_bounds (ht h)).2 (hf n h) (hma n h) hv
    refine mem_filter.mpr ⟨h,hq.1,?_⟩
    exact hq.2.trans_eq (signed_identity (ht h) (by decide : 105 ≤ 1050)).symm
  exact_mod_cast (show 792 < (T.filter joint).card from by exact_mod_cast hc)

#print axioms weighted_moment_count
#print axioms joint_count
end
end MixedCircle.Density
