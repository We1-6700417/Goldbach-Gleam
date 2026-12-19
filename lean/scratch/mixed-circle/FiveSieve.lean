import FiveTable

open Finset
namespace MixedCircle.Wheel.Five

private theorem density_mono {n : ℕ} (he : 2 ∣ n) (ps : List ℕ)
    (h : ∀ p ∈ ps, 2 ≤ p) :
    0 ≤ density 2 ps ∧ density 2 ps ≤ density n ps := by
  induction ps with
  | nil => simp [density]
  | cons p ps ih =>
    obtain ⟨ha, hb⟩ := ih fun q hq => h q (List.mem_cons_of_mem p hq)
    have h2 := h p List.mem_cons_self
    have h2' : (2:ℚ) ≤ p := by exact_mod_cast h2
    have hpos : (0:ℚ) < p := by linarith
    let r (m : ℕ) := (if p ∣ m then 1 else 2 : ℚ)
    have hr : r n ≤ r 2 := by
      unfold r
      by_cases hp : p ∣ 2
      · simp only [hp, dvd_trans hp he, ite_true, le_refl]
      · simp only [hp, ite_false]
        split <;> norm_num
    have hle : r 2 ≤ p := by unfold r; split <;> linarith
    have hj : 0 ≤ 1-r 2/p := sub_nonneg.mpr ((div_le_one hpos).mpr hle)
    rw [density, density]
    exact ⟨mul_nonneg ha hj, mul_le_mul hb (sub_le_sub_left
      (div_le_div_of_nonneg_right hr hpos.le) 1) hj (ha.trans hb)⟩

private theorem avoid_card {W V : Finset ℕ} (hs : V ⊆ W) (p z : ℕ) :
    (V.card : ℚ) ≤ (avoid V p z).card + res W p z := by
  have hc := card_filter_add_card_filter_not (s := V) (fun x => Nat.ModEq p x z)
  have ht := card_le_card (filter_subset_filter (fun x => Nat.ModEq p x z) hs)
  unfold avoid res
  exact_mod_cast (show V.card ≤ (V.filter fun x => ¬ Nat.ModEq p x z).card +
    (W.filter fun x => Nat.ModEq p x z).card by omega)

private theorem combine (W : Finset ℕ) (n : ℕ) (ps : List ℕ) (B E : ℚ)
    (h : ∀ p ∈ ps, ∀ z : ℕ, res W p z ≤ B * (1000000 / p + 1 : ℕ) / 1000000 + E) :
    sift n W ps ⊆ W ∧ (W.card : ℚ) ≤ (sift n W ps).card +
      2*B*(cost ps)/1000000 + 2*E*(ps.length) := by
  induction ps with
  | nil => simp [sift, cost]
  | cons p ps ih =>
    obtain ⟨ht,hi⟩ := ih fun q hq => h q (List.mem_cons_of_mem p hq)
    have h₁ := avoid_card ht p 0
    have ht' : avoid (sift n W ps) p 0 ⊆ W := (filter_subset _ _).trans ht
    have h₂ := avoid_card ht' p n
    have h₃ := h p List.mem_cons_self 0
    have h₄ := h p List.mem_cons_self n
    rw [sift, cost, List.length_cons]
    refine ⟨(filter_subset _ _).trans ht', ?_⟩
    push_cast at h₃ h₄ ⊢
    linarith only [hi,h₁,h₂,h₃,h₄]

private theorem main_bounds (n : ℕ) (d z : ℕ) (hd : 0 < d)
    (hco : ∀ p ∈ small, d.Coprime p) :
    |res (sift n I small) d z - 500000000000000000 * density n small / d| ≤
      847288609443 := by
  have h := sift_progression (a := H/2) (b := H) (by unfold H; decide) n small
    (fun p hp => lt_of_lt_of_le (by decide) (small_ok p hp).1) small_coprime d z hd hco
  rw [show (H:ℚ) - ↑(H/2) = 500000000000000000 by norm_num [H]] at h
  exact h

private theorem tail_estimate {n : ℕ} (he : 2 ∣ n) :
    (1116000000000000:ℚ) ≤ ((sift n (sift n I small) tail).card : ℚ) := by
  let W := sift n I small
  let B := 500000000000000000 * density n small
  let E : ℚ := 847288609443
  have hlo : 9574000000000000 ≤ B := density_check.trans
    (mul_le_mul_of_nonneg_left (density_mono he small (fun p hp => (small_ok p hp).1)).2
      (by norm_num))
  have hB : 0 ≤ B := (by norm_num : (0:ℚ) ≤ 9574000000000000).trans hlo
  have hw : B-E ≤ (W.card : ℚ) := by
    have h := (abs_le.mp (main_bounds n 1 0 (by decide) (fun _ _ => Nat.coprime_one_left _))).1
    have hh : res W 1 0 = W.card := by
      unfold res
      rw [filter_true_of_mem (fun _ _ => Nat.modEq_one)]
    change -E ≤ res W 1 0 - B/↑(1 : ℕ) at h
    rw [hh, Nat.cast_one, div_one] at h
    linarith only [h]
  have ha (p : ℕ) (hp : p ∈ tail) (z : ℕ) :
      res W p z ≤ B * (1000000 / p + 1 : ℕ) / 1000000 + E := by
    obtain ⟨_,h98,hcop⟩ := tail_spec.mp hp
    have hpos : 0 < p := by omega
    have ht := (abs_le.mp (main_bounds n p z hpos
      (Nat.coprime_list_prod_right_iff.mp hcop))).2
    have hi : (1000000:ℚ) ≤ (p:ℚ) * ↑(1000000 / p + 1 : ℕ) := by
      exact_mod_cast (Nat.lt_mul_div_succ 1000000 hpos).le
    have hp' := (Nat.cast_pos.mpr hpos : 0 < (p:ℚ))
    have hx : B / p ≤ B * (1000000 / p + 1 : ℕ) / 1000000 := by
      apply (div_le_div_iff₀ hp' (by norm_num : (0:ℚ) < 1000000)).mpr
      linarith only [mul_le_mul_of_nonneg_left hi hB]
    change res W p z - B/p ≤ E at ht
    linarith only [ht,hx]
  have hb := (combine W n tail B E ha).2
  have hc : ((cost tail):ℚ) ≤ 426000 := by exact_mod_cast table_cost.1
  have hl : (tail.length:ℚ) ≤ 177 := by exact_mod_cast table_cost.2
  change (1116000000000000:ℚ) ≤ (sift n W tail).card
  unfold E at hb hw
  linarith only [hw,hb,hlo,hl,mul_le_mul_of_nonneg_left hc hB]

def sifted (n : ℕ) := sift n (sift n I small) tail

theorem window_count {n : ℕ} (he : Even n) :
    1116000000000000 ≤ (sifted n).card := by
  have hh := tail_estimate (even_iff_two_dvd.mp he)
  unfold sifted
  exact_mod_cast hh

#print axioms window_count
end MixedCircle.Wheel.Five
