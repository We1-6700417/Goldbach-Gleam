import MixedOrthogonality
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Sum

open Finset Real
open ArithmeticFunction hiding log id
open Chebyshev
namespace MixedCircle.Thirty
noncomputable section

def F (N : ℕ) : ℝ := log N.factorial - log (N/2).factorial - log (N/3).factorial
  - log (N/5).factorial + log (N/30).factorial

theorem factorial_expand (N M : ℕ) (hm : M ≤ N) :
    log M.factorial = ∑ d ∈ Ioc 0 N, (↑(M / d) : ℝ) * Λ d := by
  rw [← Real.sum_log_add_one_eq_log_factorial]
  calc
    _ = ∑ k ∈ range M, ∑ d ∈ Ioc 0 N, if d ∣ k + 1 then Λ d else 0 := by
      refine sum_congr rfl fun k hk => ?_
      have hdiv : (k + 1).divisors = (Ioc 0 N).filter (fun d => d ∣ k + 1) := by
        ext d
        simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
        constructor
        · rintro ⟨hd, _⟩
          have hk' := mem_range.mp hk
          have h := Nat.le_of_dvd (by omega) hd
          exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), by omega⟩, hd⟩
        · exact fun h => ⟨h.2, by omega⟩
      rw [← sum_filter, ← hdiv, vonMangoldt_sum, Nat.cast_add, Nat.cast_one]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]

private theorem cut_bound (k : ℕ) :
    k/2 + k/3 + k/5 ≤ k + k/30 ∧ k + k/30 ≤ k/2 + k/3 + k/5 + 1 := by
  have hc : ∀ x : Fin 30, x.val/2 + x.val/3 + x.val/5 ≤ x.val ∧
      x.val ≤ x.val/2 + x.val/3 + x.val/5 + 1 := by decide
  have hr := hc ⟨k % 30, by omega⟩
  dsimp at hr
  omega

def cut (k : ℕ) : ℝ := (k : ℝ) - ↑(k / 2) - ↑(k / 3) - ↑(k / 5) + ↑(k / 30)

theorem cut_mem (k : ℕ) : 0 ≤ cut k ∧ cut k ≤ 1 := by
  obtain ⟨h1, h2⟩ := cut_bound k
  unfold cut
  have h1' : (↑(k/2) : ℝ) + ↑(k/3) + ↑(k/5) ≤ k + ↑(k/30) := by exact_mod_cast h1
  have h2' : (k : ℝ) + ↑(k/30) ≤ ↑(k/2) + ↑(k/3) + ↑(k/5) + 1 := by exact_mod_cast h2
  constructor <;> linarith

private theorem cut_extra (k : ℕ) (hk : 7 ≤ k) (h10 : k < 10) : cut k = 1 := by
  have h : k + k/30 = k/2 + k/3 + k/5 + 1 := by omega
  have he : (k : ℝ) + ↑(k/30) = ↑(k/2) + ↑(k/3) + ↑(k/5) + 1 := by exact_mod_cast h
  unfold cut
  linarith

private theorem cut_eq (k : ℕ) (hk : 0 < k) (h6 : k < 6) : cut k = 1 := by
  have h : k + k/30 = k/2 + k/3 + k/5 + 1 := by omega
  have he : (k : ℝ) + ↑(k/30) = ↑(k/2) + ↑(k/3) + ↑(k/5) + 1 := by exact_mod_cast h
  unfold cut
  linarith

theorem F_sum (N : ℕ) : F N = ∑ d ∈ Ioc 0 N, cut (N / d) * Λ d := by
  unfold F
  rw [factorial_expand N N le_rfl, factorial_expand N _ (Nat.div_le_self _ 2),
    factorial_expand N _ (Nat.div_le_self _ 3), factorial_expand N _ (Nat.div_le_self _ 5),
    factorial_expand N _ (Nat.div_le_self _ 30)]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [cut, sub_mul, add_mul, Nat.div_div_eq_div_mul, Nat.mul_comm d]


theorem F_upper (N : ℕ) : F N ≤ ψ N := by
  rw [F_sum, psi, Nat.floor_natCast]
  refine sum_le_sum fun d _ => ?_
  exact (mul_le_mul_of_nonneg_right (cut_mem _).2 vonMangoldt_nonneg).trans (one_mul _).le

theorem F_lower (N : ℕ) : ψ N - ψ (↑(N / 6) : ℝ) + (ψ (↑(N / 7) : ℝ) - ψ (↑(N / 10) : ℝ)) ≤ F N := by
  simp only [F_sum, psi, Nat.floor_natCast]
  have hsub : Ioc 0 (N / 6) ⊆ Ioc 0 N :=
    fun d hd => mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2.trans (Nat.div_le_self _ _)⟩
  have hsub' : Ioc 0 (N / 10) ⊆ Ioc 0 (N / 7) :=
    fun d hd => mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2.trans (by omega)⟩
  let A := Ioc 0 N \ Ioc 0 (N/6)
  let B := Ioc 0 (N/7) \ Ioc 0 (N/10)
  have hdj : Disjoint A B := by
    apply disjoint_left.mpr
    intro d h1 h2
    simp only [A, B, mem_sdiff, mem_Ioc] at h1 h2
    omega
  have hs : A ∪ B ⊆ Ioc 0 N := by
    intro d hd
    simp only [A, B, mem_union, mem_sdiff, mem_Ioc] at hd ⊢
    omega
  rw [← sum_sdiff_eq_sub hsub, ← sum_sdiff_eq_sub hsub', ← sum_union hdj]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun d _ _ => mul_nonneg (cut_mem _).1 vonMangoldt_nonneg))
  refine sum_le_sum fun d hd => ?_
  rcases mem_union.mp hd with hd | hd
  · simp only [A, mem_sdiff, mem_Ioc] at hd
    have hlt : N / d < 6 := (Nat.div_lt_iff_lt_mul hd.1.1).mpr (by omega)
    rw [cut_eq _ (Nat.div_pos hd.1.2 hd.1.1) hlt, one_mul]
  · simp only [B, mem_sdiff, mem_Ioc] at hd
    have hlt : N / d < 10 := (Nat.div_lt_iff_lt_mul hd.1.1).mpr (by omega)
    have hge : 7 ≤ N / d := (Nat.le_div_iff_mul_le hd.1.1).mpr (by omega)
    rw [cut_extra _ hge hlt, one_mul]

theorem log_factorial_error (N d : ℕ) (hd : 1 ≤ d) (hN : d ≤ N) :
    |log (N / d).factorial - ((N : ℝ) / d * (log N - log d) - N / d)| ≤ log N + 1 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hN' : (d : ℝ) ≤ N := by exact_mod_cast hN
  have hd0 : 0 < (d : ℝ) := by linarith
  have hN0 : 0 < (N : ℝ) := by linarith
  have hx : (1 : ℝ) ≤ (N : ℝ) / d := (one_le_div hd0).mpr hN'
  have hu := Real.sum_log_le hx
  have hl := Real.le_sum_log hx
  rw [Nat.floor_div_eq_div, Real.sum_log_eq_log_factorial, Real.log_div hN0.ne' hd0.ne'] at hu hl
  have hn : 0 ≤ log d := Real.log_nonneg hd'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def A : ℝ := log 2 / 2 + log 3 / 3 + log 5 / 5 - log 30 / 30

theorem A_bound : 0.92129 ≤ A ∧ A ≤ 0.92130 := by
  have hlog : log 30 = log 2 + log 3 + log 5 := by
    rw [show (30:ℝ) = 2*3*5 by norm_num, log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
  unfold A
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9,
    log_three_gt_d9, log_three_lt_d9, log_five_gt_d9, log_five_lt_d9]

theorem F_bound (N : ℕ) (hN : 30 ≤ N) :
    |F N - A * N| ≤ 5 * (log N + 1) := by
  have h1 := abs_le.mp (log_factorial_error N 1 (by decide) (by omega))
  have h2 := abs_le.mp (log_factorial_error N 2 (by decide) (by omega))
  have h3 := abs_le.mp (log_factorial_error N 3 (by decide) (by omega))
  have h5 := abs_le.mp (log_factorial_error N 5 (by decide) (by omega))
  have h30 := abs_le.mp (log_factorial_error N 30 (by decide) hN)
  norm_num only [Nat.cast_ofNat, Nat.cast_one, Nat.div_one, Real.log_one, div_one, sub_zero]
    at h1 h2 h3 h5 h30
  unfold F A
  apply abs_le.mpr
  constructor <;> linarith


private theorem log_H : log (H:ℝ) ≤ 41.447 := by
  have hl : log (10:ℝ) = log 2 + log 5 := by
    rw [show (10:ℝ) = 2*5 by norm_num, log_mul (by norm_num) (by norm_num)]
  unfold H
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
  norm_num
  linarith [log_two_lt_d9, log_five_lt_d9]

theorem log_C : log (C : ℝ) ≤ 43 := by
  have hl : log (C : ℝ) = log 2 + log 2 + log (H : ℝ) := by
    have hcast : (C:ℝ) = 2 * 2 * (H:ℝ) := by unfold C H; norm_num
    rw [hcast, log_mul (by norm_num) (by unfold H; positivity), log_mul (by norm_num) (by norm_num)]
  linarith [log_H, log_two_lt_d9]

theorem psi_thirty_bounds (N : ℕ) (hN : 30 ≤ N) (hC : N ≤ C) :
    0.92129 * N - 220 ≤ ψ N ∧ ψ N - ψ (↑(N/6) : ℝ) +
      (ψ (↑(N/7) : ℝ) - ψ (↑(N/10) : ℝ)) ≤ 0.92130 * N + 220 := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl := (Real.log_le_log hpos (Nat.cast_le.mpr hC)).trans log_C
  have ha := mul_le_mul_of_nonneg_right A_bound.1 hpos.le
  have hb := mul_le_mul_of_nonneg_right A_bound.2 hpos.le
  have hf := abs_le.mp (F_bound N hN)
  constructor
  · exact le_trans (by linarith) (F_upper N)
  · exact le_trans (F_lower N) (by linarith)

theorem psi_upper (N : ℕ) (hC : N ≤ C) :
    ψ N ≤ 1.07685 * N + 1000 * √(N : ℝ) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hN : 210 ≤ N
    · have hr6 := ih (N/6) (by omega) (by omega)
      have hr10 := ih (N/10) (by omega) (by omega)
      have hd6 : 6 * (↑(N / 6) : ℝ) ≤ N := by exact_mod_cast Nat.mul_div_le N 6
      have hd10 : 10 * (↑(N / 10) : ℝ) ≤ N := by exact_mod_cast Nat.mul_div_le N 10
      have hd7 : (N : ℝ) ≤ 7 * ↑(N / 7) + 7 := by
        exact_mod_cast (show N ≤ 7 * (N / 7) + 7 by omega)
      have hh : (210:ℝ) ≤ N := by exact_mod_cast hN
      have hs : 14 ≤ √(N : ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
      have h6 : √(↑(N / 6) : ℝ) ≤ 0.41 * √(N : ℝ) := by
        rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
        exact ⟨by positivity, by linarith⟩
      have h10 : √(↑(N / 10) : ℝ) ≤ 0.32 * √(N : ℝ) := by
        rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
        exact ⟨by positivity, by linarith⟩
      have hr7 := (psi_thirty_bounds (N/7) (by omega) (by omega)).1
      linarith [(psi_thirty_bounds N (by omega) hC).2]
    · have hn : (N:ℝ) < 210 := by exact_mod_cast not_le.mp hN
      by_cases hp : 1 ≤ N
      · have hp' : (1:ℝ) ≤ N := by exact_mod_cast hp
        have hlog := (Real.log_le_log (by linarith : (0:ℝ) < N) (Nat.cast_le.mpr hC)).trans log_C
        have hs : 1 ≤ √(N:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
        have h4 : log 4 ≤ 2 := by
          rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
          norm_num
          linarith [log_two_lt_d9]
        have ht := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg N : (0:ℝ) ≤ N)
        have hr := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg (N : ℝ))
        linarith [psi_le hp']
      · rw [show N = 0 by omega, Nat.cast_zero, psi_zero, Real.sqrt_zero]
        norm_num

theorem first_theta_floor :
    382863900000000000 ≤ θ H - θ (↑(H/2) : ℝ) := by
  have hlarge := (psi_thirty_bounds H (by unfold H; decide) (by unfold H C; decide)).1
  have hsmall := psi_upper (H/2) (by unfold H C; decide)
  have hs2 : √(↑(H/2) : ℝ) ≤ 1000000000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by unfold H; norm_num⟩
  have herr := psi_sub_theta_le (x := (H:ℝ)) (by unfold H; norm_num)
  have hs : √(H:ℝ) ≤ 1000000000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by unfold H; norm_num⟩
  have hlog := mul_le_mul hs log_H
    (Real.log_nonneg (by unfold H; norm_num : (1:ℝ) ≤ H)) (by norm_num)
  have hcast : (H : ℝ) = 1000000000000000000 := by unfold H; norm_num
  have hcast2 : (↑(H/2) : ℝ) = 500000000000000000 := by unfold H; norm_num
  linarith only [hlarge, hsmall, hs2, herr, hlog, hcast, hcast2, theta_le_psi (↑(H/2) : ℝ)]

theorem count_bound (N M : ℕ) (hle : M ≤ N) :
    θ N - θ M ≤ ((Ioc M N).filter Nat.Prime).card * log N := by
  unfold theta
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hsub : (Ioc 0 M).filter Nat.Prime ⊆ (Ioc 0 N).filter Nat.Prime := by
    intro d hd
    obtain ⟨hd, hprime⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1, (mem_Ioc.mp hd).2.trans hle⟩, hprime⟩
  have hs : (Ioc 0 N).filter Nat.Prime \ (Ioc 0 M).filter Nat.Prime =
      (Ioc M N).filter Nat.Prime := by
    ext d
    simp only [mem_sdiff, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hd, hdn⟩, hp⟩, hnot⟩
      exact ⟨⟨lt_of_not_ge fun h => hnot ⟨⟨hd,h⟩,hp⟩, hdn⟩, hp⟩
    · rintro ⟨⟨hd, hdn⟩, hp⟩
      exact ⟨⟨⟨by omega, hdn⟩, hp⟩, fun h => not_le_of_gt hd h.1.2⟩
  rw [← sum_sdiff_eq_sub hsub, hs, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => Real.log_le_log ?_ ?_
  · exact Nat.cast_pos.mpr (mem_filter.mp hp).2.pos
  · exact Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).2

theorem first_window_prime_floor : 9237000000000000 ≤ (I.filter Nat.Prime).card := by
  have h : 382863900000000000 ≤ ((I.filter Nat.Prime).card : ℝ) * 41.447 :=
    (first_theta_floor.trans (count_bound H (H/2) (Nat.div_le_self _ _))).trans
      (mul_le_mul_of_nonneg_left log_H (Nat.cast_nonneg _))
  have aux (c : ℕ) (hc : 382863900000000000 ≤ (c : ℝ) * 41.447) :
      9237000000000000 ≤ c := by
    have hr : (9237000000000000 : ℝ) ≤ c := by linarith
    exact_mod_cast hr
  exact aux _ h


theorem pair_proportions (n : ℕ) :
    ((I.filter Nat.Prime).card ≤ 64 * (pairs n).card →
      143920000000000 ≤ (pairs n).card) ∧
    (3 * (I.filter Nat.Prime).card ≤ 100 * (pairs n).card →
      277000000000000 ≤ (pairs n).card) := by
  have aux (a b : ℕ) (ha : 9237000000000000 ≤ a) :
      (a ≤ 64 * b → 143920000000000 ≤ b) ∧
      (3 * a ≤ 100 * b → 277000000000000 ≤ b) := by omega
  exact aux _ _ first_window_prime_floor

theorem interval_count_bound (M N : ℕ) (hMN : M ≤ N) (hN : 30 ≤ N) (hC : N ≤ C) :
    0.92129 * N - 1.07685 * M - 2200000000000 ≤
      (((Ioc M N).filter Nat.Prime).card : ℝ) * 43 := by
  have hM := psi_upper M (hMN.trans hC)
  have hlo := (psi_thirty_bounds N hN hC).1
  have herr := psi_sub_theta_le (x := (N:ℝ))
    (by exact_mod_cast (show 1 ≤ N by omega))
  have hc : (C : ℝ) = 4000000000000000000 := by unfold C; norm_num
  have hs (k : ℕ) (hk : k ≤ C) : √(k:ℝ) ≤ 2000000000 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    exact (Nat.cast_le.mpr hk : (k:ℝ) ≤ C).trans (by rw [hc]; norm_num)
  have hlog := (Real.log_le_log
    (Nat.cast_pos.mpr (show 0 < N by omega)) (Nat.cast_le.mpr hC)).trans log_C
  have hp := mul_le_mul (hs N hC) hlog
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) (by norm_num)
  have hcard := (count_bound N M hMN).trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
  linarith only [hcard, hp, hM, hlo, herr, hs M (hMN.trans hC), theta_le_psi M]

theorem second_window_prime_floor : 6100000000000000 ≤ (J.filter Nat.Prime).card := by
  let M := L - H
  let N := C - H / 2 - 1
  have h := interval_count_bound M N (by unfold M N L H C; decide)
    (by unfold N C H; decide) (by unfold N C H; decide)
  have hm : (M:ℝ) = 2746994889972252672 := by unfold M L H; norm_num
  have hn : (N:ℝ) = 3499999999999999999 := by unfold N C H; norm_num
  have hr : (6100000000000000:ℝ) ≤ ((Ioc M N).filter Nat.Prime).card := by
    linarith only [h,hm,hn]
  have ht : 6100000000000000 ≤ ((Ioc M N).filter Nat.Prime).card := by exact_mod_cast hr
  refine ht.trans (card_le_card (filter_subset_filter _ ?_))
  exact Ioc_subset_Icc_self

#print axioms first_theta_floor
#print axioms first_window_prime_floor
#print axioms second_window_prime_floor
#print axioms pair_proportions
end
end MixedCircle.Thirty
