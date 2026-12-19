import MixedOrthogonality

open Finset
namespace MixedCircle.Density
noncomputable section

/-- A moment with the same threshold as the normalized first moment. -/
theorem successes {T : Finset ℕ} {k : ℕ} (hk : 1 ≤ k) (d f : ℕ → ℝ)
    (hf : ∀ n ∈ T, 0 ≤ f n) (hd : ∀ n ∈ T, d n ≤ f n)
    {B : ℝ} (hlo : B ≤ ∑ n ∈ T, d n) (hhi : (∑ n ∈ T, f n ^ k) < B) :
    B < ((T.filter fun n => 0 < d n).card : ℝ) := by
  let G := T.filter fun n => 0 < d n
  have ht : G ⊆ T := filter_subset _ _
  have hpos : (∑ n ∈ T, d n) ≤ ∑ n ∈ G, f n := by
    unfold G
    rw [sum_filter]
    apply sum_le_sum
    intro n hn
    split
    · exact hd n hn
    · exact le_of_not_gt (by assumption)
  have hbern : (∑ n ∈ G, (1+(k : ℝ)*(f n-1))) ≤ ∑ n ∈ T, f n^k := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht (fun n hn _ => pow_nonneg (hf n hn) k))
    exact sum_le_sum fun n hn =>
      one_add_mul_sub_le_pow (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (hf n (ht hn))) k
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at hbern
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  change B < (G.card : ℝ)
  by_contra! h
  have h₁ := mul_le_mul_of_nonneg_left (hlo.trans hpos) (by positivity : 0 ≤ (k:ℝ))
  have h₂ := mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr h)
  linarith only [hbern,hhi,h₁,h₂]

def good (n : ℕ) : Prop :=
  -(H : ℝ)/4 < coeff (arcs 1050 \ arcs 105) n + coeff (unit \ arcs 1050) n

theorem signed_successes {T : Finset ℕ} (ht : T ⊆ Icc L C) {k : ℕ} (hk : 1 ≤ k)
    {a B : ℝ} (ha : 0 < a) (f : ℕ → ℝ) (hf : ∀ n ∈ T, 0 ≤ f n)
    (hm : ∀ n ∈ T, mass n - (coeff (arcs 105) n - (H : ℝ)/4) ≤ f n)
    (hlo : B ≤ ∑ n ∈ T, a * (mass n - (coeff (arcs 105) n - (H : ℝ)/4)))
    (hhi : (∑ n ∈ T, (a * f n) ^ k) < B) :
    B < (@Finset.filter ℕ good (Classical.decPred _) T).card := by
  classical
  let d (n : ℕ) := a * (mass n - (coeff (arcs 105) n - (H : ℝ)/4))
  have he : T.filter good = T.filter (fun n => 0 < d n) := by
    apply filter_congr
    intro n hn
    exact (signed_iff (ht hn)).trans (sub_pos.symm.trans
      (mul_pos_iff_of_pos_left ha).symm)
  rw [he]
  exact successes hk d (fun n => a * f n) (fun n hn => mul_nonneg ha.le (hf n hn))
    (fun n hn => mul_le_mul_of_nonneg_left (hm n hn) ha.le) hlo hhi

#print axioms successes
#print axioms signed_successes
end
end MixedCircle.Density
