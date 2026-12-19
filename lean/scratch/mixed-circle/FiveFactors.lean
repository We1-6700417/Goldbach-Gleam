import FiveSieve

open Finset
namespace MixedCircle.Wheel.Five

theorem sift_spec {n x : ℕ} {W : Finset ℕ} {ps : List ℕ}
    (h : x ∈ sift n W ps) :
    x ∈ W ∧ ∀ p ∈ ps, ¬ Nat.ModEq p x 0 ∧ ¬ Nat.ModEq p x n := by
  induction ps with
  | nil => exact ⟨h, fun _ hnil => by simp at hnil⟩
  | cons p ps ih =>
    obtain ⟨h',hn⟩ := mem_filter.mp h
    obtain ⟨hx,hz⟩ := mem_filter.mp h'
    obtain ⟨hw, ht⟩ := ih hx
    refine ⟨hw, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hz,hn⟩
    · exact ht q hq

theorem sifted_spec {n x : ℕ} {ps qs : List ℕ}
    (hc : ∀ {p : ℕ}, p.Prime → p < 1233 → p ∈ ps ++ qs)
    (h : x ∈ sift n (sift n I qs) ps) :
    x ∈ I ∧ ∀ p : ℕ, p.Prime → p < 1233 → ¬ Nat.ModEq p x 0 ∧ ¬ Nat.ModEq p x n := by
  obtain ⟨hx,ht⟩ := sift_spec h
  obtain ⟨hi,hs⟩ := sift_spec hx
  refine ⟨hi, fun p hp hlt => ?_⟩
  exact (List.mem_append.mp (hc hp hlt)).elim (ht p) (hs p)

private theorem lower_prod (ps : List ℕ) (h : ∀ p ∈ ps, 1233 ≤ p) :
    1233 ^ ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h p List.mem_cons_self)
      (ih fun q hq => h q (List.mem_cons_of_mem p hq))

theorem five_of_rough {x : ℕ} (hx : 0 < x) (hu : x ≤ 3500000000000000000)
    (h : ∀ p : ℕ, p.Prime → p < 1233 → ¬p ∣ x) : x.primeFactorsList.length ≤ 5 := by
  have hh := lower_prod x.primeFactorsList (fun p hp => le_of_not_gt fun hlt =>
    h p (Nat.prime_of_mem_primeFactorsList hp) hlt (Nat.dvd_of_mem_primeFactorsList hp))
  rw [Nat.prod_primeFactorsList hx.ne'] at hh
  by_contra! hf
  have bad := (Nat.pow_le_pow_right (by decide : 1 ≤ 1233)
    (show 6 ≤ x.primeFactorsList.length by omega)).trans (hh.trans hu)
  exact (by decide : ¬ (1233:ℕ)^6 ≤ 3500000000000000000) bad

theorem both_five {n x : ℕ} (hn : n ∈ Icc L C) {ps qs : List ℕ}
    (hcover : ∀ {p : ℕ}, p.Prime → p < 1233 → p ∈ ps ++ qs)
    (hx : x ∈ sift n (sift n I qs) ps) :
    x ∈ I ∧ n-x ∈ J ∧ x.primeFactorsList.length ≤ 5 ∧ (n-x).primeFactorsList.length ≤ 5 := by
  obtain ⟨hi,h⟩ := sifted_spec hcover hx
  obtain ⟨hle,hj⟩ := reflection hn hi
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
  obtain ⟨hc,hd⟩ := mem_Icc.mp hj
  refine ⟨hi, hj, five_of_rough ?_ ?_ ?_, five_of_rough ?_ ?_ ?_⟩
  · exact lt_trans (by unfold H; decide) ha
  · exact hb.trans (by unfold H; decide)
  · exact fun p hp hlt hdvd => (h p hp hlt).1 (Nat.modEq_zero_iff_dvd.mpr hdvd)
  · exact lt_of_lt_of_le (by unfold L H; decide) hc
  · exact hd.trans (by unfold C H; decide)
  · exact fun p hp hlt hdvd => (h p hp hlt).2 ((Nat.modEq_iff_dvd' hle).mpr hdvd)

def fivePairs (n : ℕ) : Finset ℕ :=
  I.filter fun x => n-x ∈ J ∧ x.primeFactorsList.length ≤ 5 ∧ (n-x).primeFactorsList.length ≤ 5

theorem pointwise_five_count {n : ℕ} (hn : n ∈ Icc L C) (he : Even n) :
    1116000000000000 ≤ (fivePairs n).card := by
  have hsub (ps qs : List ℕ) (hh : ∀ {p : ℕ}, p.Prime → p < 1233 → p ∈ ps ++ qs) :
      sift n (sift n I qs) ps ⊆ fivePairs n := by
    intro x hx
    unfold fivePairs
    exact mem_filter.mpr (both_five hn hh hx)
  exact (window_count he).trans (card_le_card (hsub tail small cover))

noncomputable def weightSum (n : ℕ) (W : Finset ℕ) : ℝ :=
  ∑ x ∈ W, Real.log x * Real.log (n-x : ℕ)

private theorem mass_floor {n : ℕ} (hn : n ∈ Icc L C)
    (W : Finset ℕ) (hi : W ⊆ I) (hw : 1116000000000000 ≤ W.card) :
    1.938 * (H : ℝ) < weightSum n W := by
  unfold weightSum
  have hcard : (1116000000000000 : ℝ) ≤ W.card := by exact_mod_cast hw
  have hc : 1737.08 * (W.card : ℝ) = ∑ _x ∈ W, (1737.08 : ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
  have ht : 1.938 * (H : ℝ) < 1737.08 * (W.card : ℝ) := by
    unfold H
    push_cast
    linarith only [hcard]
  rw [hc] at ht
  refine lt_of_lt_of_le ht ?_
  apply sum_le_sum
  intro x hx
  exact (pair_weight_bounds hn (hi hx)).1.le

theorem pointwise_five_mass {n : ℕ} (hn : n ∈ Icc L C) (he : Even n) :
    1.938 * (H : ℝ) < weightSum n (fivePairs n) := by
  have hs : fivePairs n ⊆ I := by unfold fivePairs; exact filter_subset _ _
  have hcount := pointwise_five_count hn he
  generalize fivePairs n = W at hs hcount ⊢
  exact mass_floor hn W hs hcount

#print axioms pointwise_five_count
#print axioms pointwise_five_mass
end MixedCircle.Wheel.Five
