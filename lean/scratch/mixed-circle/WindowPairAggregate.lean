import ChebyshevThirty

open Finset
namespace MixedCircle.Thirty
noncomputable section

def targets := (Icc L C).filter Even
def Q := (Ioc 2899000000000000000 3407000000000000000).filter Nat.Prime
def P (q : ℕ) := (Ioc (max (H/2) (L-q)) (min H (C-q))).filter Nat.Prime

private theorem linear_floor (a b K : ℕ) (ha : a ≤ b) (hb : 30 ≤ b) (hc : b ≤ C)
    (h : 4300000*K + 107685*a + 220000000000000000 ≤ 92129*b) :
    K ≤ ((Ioc a b).filter Nat.Prime).card := by
  have hr : (4300000:ℝ)*K + 107685*a + 220000000000000000 ≤ 92129*b := by exact_mod_cast h
  have h' : (K : ℝ) ≤ ((Ioc a b).filter Nat.Prime).card := by
    linarith only [hr,interval_count_bound a b ha hb hc]
  exact_mod_cast h'

theorem Q_floor : 396000000000000 ≤ Q.card :=
  linear_floor 2899000000000000000 3407000000000000000 396000000000000
    (by decide) (by decide) (by unfold C; decide) (by decide)

theorem P_floor {q : ℕ} (hq : q ∈ Q) : 183000000000000 ≤ (P q).card := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hq).1
  apply linear_floor
  all_goals norm_num [L,H,C]
  all_goals omega

private theorem target_map {p q : ℕ} (hq : q ∈ Q) (hp : p ∈ P q) :
    p+q ∈ targets ∧ p ∈ pairs (p+q) := by
  obtain ⟨hqi,hq'⟩ := mem_filter.mp hq
  obtain ⟨hpi,hp'⟩ := mem_filter.mp hp
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hqi
  obtain ⟨h3,h4⟩ := mem_Ioc.mp hpi
  have hH : 2 < H/2 := by unfold H; decide
  have hC : q ≤ C := h2.trans (by unfold C; decide)
  have he : Even (p+q) := (hp'.odd_of_ne_two (by omega)).add_odd (hq'.odd_of_ne_two (by omega))
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,he⟩,
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hp'⟩,?_⟩⟩
  rw [Nat.add_sub_cancel_left]
  exact hq'

private theorem count_injection (qa t : Finset ℕ) (pa f : ℕ → Finset ℕ)
    (hmap : ∀ {q p : ℕ}, q ∈ qa → p ∈ pa q → p+q ∈ t ∧ p ∈ f (p+q)) :
    (qa.sigma pa).card ≤ (t.sigma f).card := by
  refine card_le_card_of_injOn (fun z => ⟨z.2+z.1,z.2⟩) ?_ ?_
  · intro z hz
    obtain ⟨hq,hp⟩ := mem_sigma.mp hz
    exact mem_sigma.mpr (hmap hq hp)
  · rintro ⟨q,p⟩ _ ⟨q',p'⟩ _ h
    have heq : (p+q,p) = (p'+q',p') :=
      congrArg (fun z : Σ _ : ℕ, ℕ => (z.1,z.2)) h
    obtain ⟨h1,h2⟩ := Prod.mk.inj heq
    have h3 : q = q' := by omega
    rw [h3,h2]

private theorem count_bound_general (qa t : Finset ℕ) (pa f : ℕ → Finset ℕ)
    (hmap : ∀ {q p : ℕ}, q ∈ qa → p ∈ pa q → p+q ∈ t ∧ p ∈ f (p+q))
    (hq : 396000000000000 ≤ qa.card)
    (hp : ∀ q ∈ qa, 183000000000000 ≤ (pa q).card) :
    396000000000000 * 183000000000000 ≤ ∑ n ∈ t, (f n).card := by
  rw [← card_sigma]
  refine le_trans ?_ (count_injection qa t pa f hmap)
  rw [card_sigma]
  calc
    _ ≤ qa.card * 183000000000000 := Nat.mul_le_mul_right _ hq
    _ = ∑ _ ∈ qa, (183000000000000 : ℕ) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := sum_le_sum hp

theorem aggregate_floor :
    396000000000000 * 183000000000000 ≤ ∑ n ∈ targets, (pairs n).card :=
  count_bound_general Q targets P pairs (fun hg hp => target_map hg hp)
    Q_floor (fun _ hg => P_floor hg)

private theorem targets_card : targets.card ≤ 126502555013873665 := by
  have aux (l u : ℕ) : ((Icc l u).filter Even).card ≤ (Icc (l/2) (u/2)).card := by
    refine card_le_card_of_injOn (fun n => n/2) ?_ ?_
    · intro n hn
      have hi := mem_Icc.mp (mem_filter.mp hn).1
      exact mem_Icc.mpr ⟨Nat.div_le_div_right hi.1, Nat.div_le_div_right hi.2⟩
    · intro n hn m hm h
      have he := (mem_filter.mp hn).2
      have hf := (mem_filter.mp hm).2
      obtain ⟨a,ha⟩ := he
      obtain ⟨b,hb⟩ := hf
      dsimp at h
      omega
  have ht := aux L C
  rw [Nat.card_Icc] at ht
  exact ht.trans (by unfold L C; decide)

private theorem exists_avg (t : Finset ℕ) (f : ℕ → ℕ)
    (ht : t.card ≤ 126502555013873665)
    (h : 396000000000000 * 183000000000000 ≤ ∑ n ∈ t, f n) :
    ∃ n ∈ t, 570000000000 ≤ f n := by
  by_contra! hf
  have hu : (∑ n ∈ t, f n) ≤ 126502555013873665 * 570000000000 := by
    calc
      _ ≤ ∑ _ ∈ t, (570000000000:ℕ) := sum_le_sum fun n hn => (hf n hn).le
      _ = t.card * 570000000000 := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ ht
  exact (by decide : ¬ 396000000000000 * 183000000000000 ≤
    (126502555013873665:ℕ) * 570000000000) (h.trans hu)

theorem exists_large_count :
    ∃ n ∈ targets, 570000000000 ≤ (pairs n).card :=
  exists_avg targets (fun n => (pairs n).card) targets_card aggregate_floor


private theorem first_log {p : ℕ} (hp : p ∈ I) : 40 ≤ Real.log p := by
  have h1 : (2:ℕ)^58 ≤ p := (le_trans (by unfold H; decide : (2:ℕ)^58 ≤ H/2)
    (mem_Ioc.mp hp).1.le)
  have h2 := Real.log_le_log (Nat.cast_pos.mpr (by positivity : 0 < (2:ℕ)^58))
    (Nat.cast_le.mpr h1)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at h2
  norm_num at h2
  linarith [Real.log_two_gt_d9]

private theorem prime_cap : (I.filter Nat.Prime).card ≤ 27000000000000000 := by
  have hl : ((I.filter Nat.Prime).card : ℝ) * 40 ≤ Chebyshev.theta H := by
    rw [Chebyshev.theta, Nat.floor_natCast, ← nsmul_eq_mul, ← sum_const]
    have hsub : I.filter Nat.Prime ⊆ (Ioc 0 H).filter Nat.Prime := by
      intro p hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h2.pos, (mem_Ioc.mp h1).2⟩,h2⟩
    exact (sum_le_sum (s := I.filter Nat.Prime)
      (fun _ hp => first_log (mem_filter.mp hp).1)).trans
        (sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
          Real.log_nonneg (Nat.one_le_cast.mpr (mem_filter.mp hp).2.pos))
  have hb := (hl.trans (Chebyshev.theta_le_psi H)).trans (psi_upper H (by unfold H C; decide))
  have hh : (H : ℝ) = 1000000000000000000 := by unfold H; norm_num
  have hs : Real.sqrt (H:ℝ) ≤ 1000000000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by rw [hh]; norm_num⟩
  have hr : ((I.filter Nat.Prime).card : ℝ) ≤ 27000000000000000 := by linarith only [hb,hh,hs]
  exact_mod_cast hr

private theorem many_avg (t : Finset ℕ) (f : ℕ → ℕ)
    (ht : t.card ≤ 126502555013873665)
    (h : 396000000000000 * 183000000000000 ≤ ∑ n ∈ t, f n)
    (hf : ∀ n, f n ≤ 27000000000000000) :
    2200000000000 ≤ (t.filter fun n => 100000000000 ≤ f n).card := by
  let G := t.filter fun n => 100000000000 ≤ f n
  have hu : (∑ n ∈ t, f n) ≤ 126502555013873665 * 100000000000 +
      G.card * 27000000000000000 := by
    calc
      _ ≤ ∑ n ∈ t, (100000000000 + if 100000000000 ≤ f n then 27000000000000000 else 0 : ℕ) := by
        refine sum_le_sum fun n _ => ?_
        split <;> have := hf n <;> omega
      _ = t.card * 100000000000 + G.card * 27000000000000000 := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ ht) _
  have hg := h.trans hu
  change 2200000000000 ≤ G.card
  omega

theorem many_large_counts :
    2200000000000 ≤ (targets.filter fun n => 100000000000 ≤ (pairs n).card).card :=
  many_avg targets (fun n => (pairs n).card) targets_card aggregate_floor
    (fun n => (card_le_card (filter_subset (fun p => (n-p).Prime) (I.filter Nat.Prime))).trans prime_cap)


theorem aggregate_mass :
    (125000000000000000000000000000000 : ℝ) ≤ ∑ n ∈ targets, mass n := by
  have aux (t : Finset ℕ) (c : ℕ → ℕ) (m : ℕ → ℝ)
      (h : 396000000000000 * 183000000000000 ≤ ∑ n ∈ t, c n)
      (hm : ∀ n ∈ t, 1737.08 * (c n : ℝ) ≤ m n) :
      (125000000000000000000000000000000 : ℝ) ≤ ∑ n ∈ t, m n := by
    have hc : (396000000000000 : ℝ) * 183000000000000 ≤ ∑ n ∈ t, (c n : ℝ) := by
      exact_mod_cast h
    have hu := sum_le_sum hm
    rw [← mul_sum] at hu
    linarith only [hc,hu]
  exact aux targets (fun n => (pairs n).card) mass aggregate_floor
    (fun _ hn => (count_bounds (mem_filter.mp hn).1).1)

open scoped Classical in
theorem many_large_masses :
    2200000000000 ≤ (targets.filter fun n => 173708000000000 ≤ mass n).card := by
  refine many_large_counts.trans (card_le_card ?_)
  intro n hn
  obtain ⟨ht,hc⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨ht, ?_⟩
  have hr : (100000000000:ℝ) ≤ (pairs n).card := by exact_mod_cast hc
  linarith only [hr, (count_bounds (mem_filter.mp ht).1).1]

#print axioms aggregate_floor
#print axioms exists_large_count
#print axioms many_large_counts
#print axioms aggregate_mass
#print axioms many_large_masses
end
end MixedCircle.Thirty
