import FourWindowSieve

open Finset
namespace MixedCircle.Wheel.FourWindow

set_option maxRecDepth 20000 in
set_option maxHeartbeats 500000 in
theorem mass_const₁ : (2.1209:ℝ) * H < 1737.08 * (1221000000000000:ℝ) := by norm_num [H]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 500000 in
theorem mass_const₂ : (4.342:ℝ) * H < 1737.08 * (2500000000000000:ℝ) := by norm_num [H]

attribute [local irreducible] tail mid

private theorem kept_other {p n x : ℕ} (hz : ¬Nat.ModEq p x 0)
    (ha : ¬ Nat.ModEq p x (other n p)) : ¬Nat.ModEq p x n := by
  by_cases h : p ∣ n
  · exact fun he => hz (he.trans (Nat.modEq_zero_iff_dvd.mpr h))
  · simpa [other,h] using ha

private theorem spec_core {W : Finset ℕ} {ps : List ℕ} {x n : ℕ}
    (h : x ∈ cut n W ps) :
    x ∈ W ∧ ∀ p ∈ ps, ¬Nat.ModEq p x 0 ∧ ¬Nat.ModEq p x n := by
  induction ps with
  | nil => exact ⟨h,by simp⟩
  | cons p ps ih =>
    obtain ⟨h',ha⟩ := mem_filter.mp h
    obtain ⟨hx,hz⟩ := mem_filter.mp h'
    obtain ⟨hw,ht⟩ := ih hx
    exact ⟨hw,List.forall_mem_cons.mpr ⟨⟨hz,kept_other hz ha⟩,ht⟩⟩

private theorem spec_initial {W : Finset ℕ} {ps : List ℕ} {x n : ℕ}
    (h : x ∈ sift n W ps) :
    x ∈ W ∧ ∀ p ∈ ps, ¬Nat.ModEq p x 0 ∧ ¬Nat.ModEq p x n := by
  induction ps with
  | nil => exact ⟨h,by simp⟩
  | cons p ps ih =>
    obtain ⟨h',ha⟩ := mem_filter.mp h
    obtain ⟨hx,hz⟩ := mem_filter.mp h'
    obtain ⟨hw,ht⟩ := ih hx
    exact ⟨hw,List.forall_mem_cons.mpr ⟨⟨hz,ha⟩,ht⟩⟩

private theorem lower_prod (k : ℕ) (ps : List ℕ) (h : ∀ p ∈ ps, k ≤ p) :
    k ^ ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h p List.mem_cons_self)
      (ih fun q hq => h q (List.mem_cons_of_mem p hq))

theorem four_of_rough {x k : ℕ} (hx : 0 < x) (hk : 1 ≤ k) (hu : x < k^5)
    (h : ∀ p : ℕ, p.Prime → p < k → ¬p ∣ x) : x.primeFactorsList.length ≤ 4 := by
  have hh := lower_prod k x.primeFactorsList (fun p hp => le_of_not_gt fun hlt =>
    h p (Nat.prime_of_mem_primeFactorsList hp) hlt (Nat.dvd_of_mem_primeFactorsList hp))
  rw [Nat.prod_primeFactorsList hx.ne'] at hh
  by_contra! hf
  exact hu.not_ge ((Nat.pow_le_pow_right hk (show 5 ≤ x.primeFactorsList.length by omega)).trans hh)

def fourPairs (n : ℕ) : Finset ℕ :=
  I.filter fun x => n-x ∈ J ∧ x.primeFactorsList.length ≤ 4 ∧ (n-x).primeFactorsList.length ≤ 4

theorem kept_subset {n : ℕ} (hn : n ∈ Icc L C) (he : Even n) :
    kept n ⊆ fourPairs n := by
  intro x hx
  unfold kept at hx
  obtain ⟨h₁,hq⟩ := strike_spec hx
  obtain ⟨h₂,hp⟩ := strike_spec h₁
  unfold core at h₂
  obtain ⟨h₃,hm⟩ := spec_core h₂
  unfold initial at h₃
  obtain ⟨h₄,ho⟩ := mem_filter.mp h₃
  obtain ⟨hi,hs⟩ := spec_initial h₄
  have hc : ∀ p ∈ moduli, ¬Nat.ModEq p x 0 ∧ ¬Nat.ModEq p x n := by
    intro p h
    rcases List.mem_append.mp h with h | h
    · exact hm p h
    rcases List.mem_cons.mp h with rfl | h
    · change x % 2 = 1 at ho
      have hd := even_iff_two_dvd.mp he
      change x % 2 ≠ 0 % 2 ∧ x % 2 ≠ n % 2
      omega
    exact hs p h
  obtain ⟨hle,hj⟩ := reflection hn hi
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
  obtain ⟨ha',hb'⟩ := mem_Icc.mp hj
  refine mem_filter.mpr ⟨hi,hj, four_of_rough (k := 4000) ?_ (by decide) ?_ ?_,
    four_of_rough (k := 5120) ?_ (by decide) ?_ ?_⟩
  · exact lt_trans (by unfold H; decide) ha
  · exact hb.trans_lt (by unfold H; decide)
  · intro p hprim hlt hdiv
    have h := (cover hprim hlt).elim (hp p) (fun h => (hc p h).1)
    exact h (Nat.modEq_zero_iff_dvd.mpr hdiv)
  · exact lt_of_lt_of_le (by unfold L H; decide) ha'
  · exact hb'.trans_lt (by unfold C H; decide)
  · intro p hprim hlt hdiv
    have h := (cover hprim hlt).elim (hq p) (fun h => (hc p h).2)
    exact h ((Nat.modEq_iff_dvd' hle).mpr hdiv)

theorem pointwise_four {n : ℕ} (hn : n ∈ Icc L C) (he : Even n) :
    1221000000000000 ≤ (fourPairs n).card ∧
    (3 ∣ n → 2500000000000000 ≤ (fourPairs n).card) :=
  ⟨(kept_count he).1.trans (card_le_card (kept_subset hn he)),
   fun h => ((kept_count he).2 h).trans (card_le_card (kept_subset hn he))⟩

#print axioms pointwise_four
end MixedCircle.Wheel.FourWindow
