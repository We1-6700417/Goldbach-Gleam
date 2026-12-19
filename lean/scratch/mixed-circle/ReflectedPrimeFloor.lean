import ChebyshevThirty

open Finset Real
open ArithmeticFunction hiding log id
open Chebyshev
namespace MixedCircle.Thirty
noncomputable section

private def step (a k : ℕ) : ℝ := if a ≤ k then 1 else 0
private def bin (k : ℕ) : ℝ := (↑(k/70 : ℕ) : ℝ) - ↑(k/72 : ℕ) - ↑(k/2520 : ℕ)

private theorem bin_nonneg (k : ℕ) : 0 ≤ bin k := by
  have h : k/72 + k/2520 ≤ k/70 := by omega
  have hc : (↑(k/72 : ℕ) : ℝ) + ↑(k/2520 : ℕ) ≤ ↑(k/70 : ℕ) := by exact_mod_cast h
  unfold bin
  linarith

private def icut (k : ℕ) : ℤ := (k : ℤ) - ↑(k/2 : ℕ) - ↑(k/3 : ℕ) - ↑(k/5 : ℕ) + ↑(k/30 : ℕ)
private def istep (a k : ℕ) : ℤ := if a ≤ k then 1 else 0
private def ibin (k : ℕ) : ℤ := (↑(k/70 : ℕ) : ℤ) - ↑(k/72 : ℕ) - ↑(k/2520 : ℕ)

private theorem cut_compare_small : ∀ k : Fin 84,
    icut (k.val / 6) - icut (k.val / 7) ≤
    istep 6 k.val - istep 7 k.val + (istep 42 k.val - istep 49 k.val) +
    ibin k.val + istep 84 k.val := by decide

private theorem cut_compare (k : ℕ) :
    cut (k / 6) - cut (k / 7) ≤
    step 6 k - step 7 k + (step 42 k - step 49 k) + bin k + step 84 k := by
  by_cases h : k < 84
  · have hi := cut_compare_small ⟨k,h⟩
    have he : ∀ j, (icut j : ℝ) = cut j := by intro j; simp only [icut,cut,Int.cast_add,Int.cast_sub,Int.cast_natCast]
    have hs : ∀ j, (istep j k : ℝ) = step j k := by intro j; simp [istep,step]
    have hb : (ibin k : ℝ) = bin k := by simp only [ibin,bin,Int.cast_sub,Int.cast_natCast]
    have hc := Int.cast_le (R := ℝ) |>.mpr hi
    simpa only [Int.cast_sub, Int.cast_add, he, hs, hb] using hc
  · simp [step, (show 6 ≤ k by omega), (show 7 ≤ k by omega),
      (show 42 ≤ k by omega), (show 49 ≤ k by omega), (show 84 ≤ k by omega)]
    linarith [(cut_mem (k/6)).2, (cut_mem (k/7)).1, bin_nonneg k]

private theorem psi_scale (N a : ℕ) (ha : 0 < a) :
    ψ (↑(N/a) : ℝ) = ∑ d ∈ Ioc 0 N, step a (N/d) * Λ d := by
  rw [psi, Nat.floor_natCast]
  have hs : Ioc 0 (N/a) = (Ioc 0 N).filter fun d => a ≤ N/d := by
    ext d
    simp only [mem_filter, mem_Ioc]
    by_cases hd : 0 < d
    · rw [Nat.le_div_iff_mul_le hd, Nat.le_div_iff_mul_le ha, Nat.mul_comm d]
      exact ⟨fun h => ⟨⟨hd, le_trans (Nat.le_mul_of_pos_left d ha) h.2⟩, h.2⟩, fun h => ⟨hd, h.2⟩⟩
    · simp [hd]
  rw [hs, sum_filter]
  refine sum_congr rfl fun d hd => ?_
  simp only [step, ite_mul, one_mul, zero_mul]

private theorem F_scale (N a : ℕ) :
    F (N/a) = ∑ d ∈ Ioc 0 N, cut (N/d/a) * Λ d := by
  rw [F_sum]
  have hsub : Ioc 0 (N / a) ⊆ Ioc 0 N :=
    fun d hd => mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2.trans (Nat.div_le_self _ _)⟩
  have hcomm (d : ℕ) : N/d/a = N/a/d := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  simp only [hcomm]
  refine sum_subset hsub ?_
  intro d hd hn
  have hd0 := (mem_Ioc.mp hd).1
  have hlt : N/a < d := lt_of_not_ge fun h => hn (mem_Ioc.mpr ⟨hd0,h⟩)
  rw [Nat.div_eq_of_lt hlt]
  norm_num [cut]

def B (N : ℕ) := log (N/70).factorial - log (N/72).factorial - log (N/2520).factorial

private theorem B_sum (N : ℕ) :
    B N = ∑ d ∈ Ioc 0 N, bin (N/d) * Λ d := by
  unfold B
  rw [factorial_expand N _ (Nat.div_le_self _ 70), factorial_expand N _ (Nat.div_le_self _ 72),
    factorial_expand N _ (Nat.div_le_self _ 2520)]
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [bin, sub_mul, Nat.div_div_eq_div_mul, Nat.mul_comm d]

theorem reflected_compare (N : ℕ) :
    F (N/6) - F (N/7) ≤
      ψ (↑(N/6) : ℝ) - ψ (↑(N/7) : ℝ) + (ψ (↑(N/42) : ℝ) - ψ (↑(N/49) : ℝ)) +
      B N + ψ (↑(N/84) : ℝ) := by
  rw [F_scale, F_scale, psi_scale N 6 (by decide), psi_scale N 7 (by decide),
    psi_scale N 42 (by decide), psi_scale N 49 (by decide), psi_scale N 84 (by decide), B_sum]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  simpa only [sub_mul, add_mul] using mul_le_mul_of_nonneg_right (cut_compare (N/d))
    (vonMangoldt_nonneg (n := d))


theorem B_upper (N : ℕ) (hN : 2520 ≤ N) (hC : N ≤ 6*C) :
    B N ≤ 0.00183 * N + 138 := by
  have h1 := (abs_le.mp (log_factorial_error N 70 (by decide) (by omega))).2
  have h2 := (abs_le.mp (log_factorial_error N 72 (by decide) (by omega))).1
  have h3 := (abs_le.mp (log_factorial_error N 2520 (by decide) hN)).1
  norm_num only [Nat.cast_ofNat] at h1 h2 h3
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hl : log N ≤ 45 := by
    have h := Real.log_le_log hp (Nat.cast_le.mpr hC)
    rw [Nat.cast_mul, Nat.cast_ofNat, show (6:ℝ) = 2*3 by norm_num,
      Real.log_mul (by norm_num) (by unfold C; positivity),
      Real.log_mul (by norm_num) (by norm_num)] at h
    linarith [log_C, log_two_lt_d9, log_three_lt_d9]
  have h4 : log 72 - log 70 ≤ (1:ℝ)/35 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<72/70)]
  have h5 : log 2520 - log 70 ≤ 3.6 := by
    rw [← Real.log_div (by norm_num) (by norm_num), show (2520:ℝ)/70 = (2*3)^2 by norm_num,
      Real.log_pow, Real.log_mul (by norm_num) (by norm_num)]
    norm_num
    linarith [log_two_lt_d9, log_three_lt_d9]
  have h4' := mul_le_mul_of_nonneg_left h4 hp.le
  have h5' := mul_le_mul_of_nonneg_left h5 hp.le
  unfold B
  linarith only [hp,hl,h1,h2,h3,h4',h5']

private theorem F_bounds (k : ℕ) (hk : 30 ≤ k) (hC : k ≤ C) :
    0.92129 * k - 220 ≤ F k ∧ F k ≤ 0.92130 * k + 220 := by
  have hpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hl := (Real.log_le_log hpos (Nat.cast_le.mpr hC)).trans log_C
  have ha := mul_le_mul_of_nonneg_right A_bound.1 hpos.le
  have hb := mul_le_mul_of_nonneg_right A_bound.2 hpos.le
  have hf := abs_le.mp (F_bound k hk)
  constructor <;> linarith

private theorem psi_scaled_upper (N d : ℕ) (hC : N/d ≤ C) (hd : 0 < d) :
    ψ (↑(N/d) : ℝ) ≤ 1.07685 * ((N:ℝ) / d) + 2000000000000 := by
  have hs : √(↑(N/d) : ℝ) ≤ 2000000000 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    exact (Nat.cast_le.mpr hC : (↑(N/d) : ℝ) ≤ C).trans (by unfold C; norm_num)
  have hv : (↑(N/d) : ℝ) ≤ (N : ℝ) / d := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact Nat.floor_le (by positivity)
  linarith [psi_upper (N/d) hC]

private theorem psi_scaled_lower (N d : ℕ) (hC : N/d ≤ C) (hd : 30 ≤ N/d) :
    0.92129 * ((N:ℝ) / d) - 221 ≤ ψ (↑(N/d) : ℝ) := by
  have hv : (N : ℝ) / d < (↑(N/d) : ℝ) + 1 := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact Nat.lt_floor_add_one _
  linarith [(psi_thirty_bounds (N/d) hd hC).1]


theorem reflected_theta (N : ℕ) (hN : 19400000000000000000 ≤ N) (hC : N ≤ 6*C) :
    8600000000000000 ≤ θ (↑(N/6) : ℝ) - θ (↑(N/7) : ℝ) := by
  have h6 : N/6 ≤ C := by omega
  have h7 : N/7 ≤ C := by omega
  have hcl := (F_bounds (N/6) (by omega) h6).1
  have hcu := (F_bounds (N/7) (by omega) h7).2
  have hl : (N:ℝ) ≤ 6 * ↑(N/6) + 6 := by exact_mod_cast (show N ≤ 6*(N/6)+6 by omega)
  have hu : 7 * (↑(N/7):ℝ) ≤ N := by exact_mod_cast Nat.mul_div_le N 7
  have hlN : (19400000000000000000:ℝ) ≤ N := by exact_mod_cast hN
  have h42 := psi_scaled_upper N 42 (by omega) (by decide)
  have h49 := psi_scaled_lower N 49 (by omega) (by omega)
  have h84 := psi_scaled_upper N 84 (by omega) (by decide)
  norm_num only [Nat.cast_ofNat] at h42 h49 h84
  have hpsi : 8601000000000000 ≤ ψ (↑(N/6) : ℝ) - ψ (↑(N/7) : ℝ) := by
    linarith only [hlN,hl,hu,hcl,hcu,h42,h49,h84,reflected_compare N,B_upper N (by omega) hC]
  have hp : (1:ℝ) ≤ ↑(N/6) := by exact_mod_cast (show 1 ≤ N/6 by omega)
  have hs : √(↑(N/6) : ℝ) ≤ 2000000000 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    exact (Nat.cast_le.mpr h6 : (↑(N/6) : ℝ) ≤ C).trans (by unfold C; norm_num)
  have hlog := (Real.log_le_log (by linarith : (0:ℝ) < ↑(N/6)) (Nat.cast_le.mpr h6)).trans log_C
  have herr := mul_le_mul hs hlog (Real.log_nonneg hp) (by norm_num)
  linarith only [hpsi,herr,psi_sub_theta_le hp,theta_le_psi (↑(N/7) : ℝ)]

theorem reflected_count (N : ℕ) (hN : 19400000000000000000 ≤ N) (hC : N ≤ 6*C) :
    200000000000000 ≤ ((Ioc (N/7) (N/6)).filter Nat.Prime).card := by
  have h6 : N/6 ≤ C := by omega
  have hlog := (Real.log_le_log (Nat.cast_pos.mpr (show 0 < N/6 by omega))
    (Nat.cast_le.mpr h6)).trans log_C
  have h := (count_bound (N/6) (N/7) (by omega)).trans
    (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
  have hr : (200000000000000:ℝ) ≤ ((Ioc (N/7) (N/6)).filter Nat.Prime).card := by
    linarith only [h,reflected_theta N hN hC]
  exact_mod_cast hr

def reflectedPrimes (n : ℕ) := (Icc (n-H) (n-H/2-1)).filter Nat.Prime

theorem reflected_prime_floor {n : ℕ} (hn : n ∈ Icc L C) :
    200000000000000 ≤ (reflectedPrimes n).card := by
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hn
  let N := 6 * (n-H/2-1)
  have hN : 19400000000000000000 ≤ N := by unfold N H; unfold L at hlo; norm_num at *; omega
  have hC : N ≤ 6*C := by unfold N; omega
  refine (reflected_count N hN hC).trans (card_le_card (filter_subset_filter _ ?_))
  intro q hq
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hq
  apply mem_Icc.mpr
  unfold N H at h1 h2
  unfold H
  unfold C at hhi
  norm_num at *
  omega


def primeComplements (n : ℕ) := I.filter fun p => (n-p).Prime

theorem prime_complement_floor {n : ℕ} (hn : n ∈ Icc L C) :
    200000000000000 ≤ (primeComplements n).card := by
  have hq {q : ℕ} (h : q ∈ reflectedPrimes n) :
      n-H ≤ q ∧ q ≤ n-H/2-1 ∧ Nat.Prime q := by
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    exact ⟨(mem_Icc.mp h1).1,(mem_Icc.mp h1).2,h2⟩
  have hH : H ≤ n := le_trans (by unfold L H; decide) (mem_Icc.mp hn).1
  have hinj : Set.InjOn (fun q => n-q) ↑(reflectedPrimes n) := by
    intro a ha b hb he
    have h1 := hq ha
    have h2 := hq hb
    dsimp only at he
    omega
  refine (reflected_prime_floor hn).trans ?_
  rw [← card_image_iff.mpr hinj]
  refine card_le_card ?_
  intro p hp
  obtain ⟨q,hq',rfl⟩ := mem_image.mp hp
  obtain ⟨h1,h2,h3⟩ := hq hq'
  apply mem_filter.mpr
  constructor
  · apply mem_Ioc.mpr
    have hpos : 1 ≤ H := by unfold H; decide
    omega
  · rw [Nat.sub_sub_self (show q ≤ n by omega)]
    exact h3

theorem unmatched_floor {n : ℕ} (hn : n ∈ Icc L C)
    (hcount : (pairs n).card < 143920000000000) :
    9093080000000001 ≤ ((I.filter Nat.Prime) \ primeComplements n).card ∧
    56080000000001 ≤ (primeComplements n \ I.filter Nat.Prime).card := by
  have hset : (I.filter Nat.Prime) ∩ primeComplements n = pairs n := by
    ext p
    simp only [primeComplements, pairs, mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h.1.1,h.2⟩⟩
  have hs (A B : Finset ℕ) : (A \ B).card + (A ∩ B).card = A.card := by
    exact card_sdiff_add_card_inter A B
  have h1 := hs (I.filter Nat.Prime) (primeComplements n)
  have h2 := hs (primeComplements n) (I.filter Nat.Prime)
  rw [hset] at h1
  rw [inter_comm, hset] at h2
  have aux (a b c d e : ℕ) (h1 : c + e = a) (h2 : d + e = b)
      (ha : 9237000000000000 ≤ a) (hb : 200000000000000 ≤ b)
      (he : e < 143920000000000) : 9093080000000001 ≤ c ∧ 56080000000001 ≤ d := by omega
  exact aux _ _ _ _ _ h1 h2 first_window_prime_floor (prime_complement_floor hn) hcount

#print axioms reflected_compare
#print axioms B_upper
#print axioms reflected_prime_floor
#print axioms prime_complement_floor
#print axioms unmatched_floor
end
end MixedCircle.Thirty
