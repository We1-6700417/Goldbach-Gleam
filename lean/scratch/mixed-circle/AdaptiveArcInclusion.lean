import AdaptiveCutoffLower

namespace MixedCircle

def adaptiveArcs (n : ℕ) : Set ℝ :=
  {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ adaptiveQ n ∧ a ≤ q ∧ Nat.Coprime a q ∧
    |t - (a : ℝ) / (q : ℝ)| ≤ (adaptiveQ n : ℝ) / ((q : ℝ) * (n : ℝ))}

theorem fixed_arcs_subset_adaptiveArcs {n : ℕ}
    (hnL : L ≤ n) (hnC : n ≤ C) : arcs 105 ⊆ adaptiveArcs n := by
  intro t ht
  rcases ht with ⟨hu, d, hd, a, ha, hcop, hnear⟩
  obtain ⟨hd1, hd105⟩ := Finset.mem_Icc.mp hd
  obtain ⟨ha0, had⟩ := Finset.mem_Icc.mp ha
  have hQ := adaptiveQ_ge_3721 hnL
  have hQ105 : 105 ≤ adaptiveQ n := by omega
  have hdQ : d ≤ adaptiveQ n := le_trans hd105 hQ105
  have hdn : 0 < (d : ℝ) * (n : ℝ) := by
    have hdp : (0 : ℝ) < d := by exact_mod_cast hd1
    have hnp : (0 : ℝ) < n := by
      have : 0 < L := by norm_num [L]
      exact_mod_cast (lt_of_lt_of_le this hnL)
    positivity
  have hdH : 0 < (d : ℝ) * (H : ℝ) := by
    have hdp : (0 : ℝ) < d := by exact_mod_cast hd1
    have hHp : (0 : ℝ) < (H : ℝ) := by norm_num [H]
    positivity
  have hmain : (105 : ℝ) * (n : ℝ) ≤ (adaptiveQ n : ℝ) * (H : ℝ) := by
    have hnCr : (n : ℝ) ≤ (C : ℝ) := by exact_mod_cast hnC
    have hQr : (3721 : ℝ) ≤ (adaptiveQ n : ℝ) := by exact_mod_cast hQ
    norm_num [H, C] at hnCr ⊢
    have h105n : (105 : ℝ) * (n : ℝ) ≤ 420 * (H : ℝ) := by
      calc
        (105 : ℝ) * (n : ℝ) ≤ 105 * (C : ℝ) := by
          gcongr
        _ = 420 * (H : ℝ) := by norm_num [H, C]
    have h420Q : (420 : ℝ) * (H : ℝ) ≤ (adaptiveQ n : ℝ) * (H : ℝ) := by
      calc
        (420 : ℝ) * (H : ℝ) ≤ (3721 : ℝ) * (H : ℝ) := by norm_num [H]
        _ ≤ (adaptiveQ n : ℝ) * (H : ℝ) := by
          exact mul_le_mul_of_nonneg_right hQr (by positivity)
    exact h105n.trans h420Q
  refine ⟨d, a, hd1, hdQ, had, hcop, ?_⟩
  apply le_trans hnear
  apply (div_le_div_iff₀ hdH hdn).2
  calc
    (105 : ℝ) * ((d : ℝ) * (n : ℝ)) = (d : ℝ) * ((105 : ℝ) * (n : ℝ)) := by ring
    _ ≤ (d : ℝ) * ((adaptiveQ n : ℝ) * (H : ℝ)) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (adaptiveQ n : ℝ) * ((d : ℝ) * (H : ℝ)) := by ring


theorem rational_1051_mem_adaptiveArcs {n : ℕ} (hnL : L ≤ n) :
    (1 / (1051 : ℝ)) ∈ adaptiveArcs n := by
  have hQ := adaptiveQ_ge_3721 hnL
  have hq : 1051 ≤ adaptiveQ n := by omega
  refine ⟨1051, 1, by norm_num, hq, by norm_num, by norm_num, ?_⟩
  have hnpos : (0 : ℝ) < n := by
    have hLpos : 0 < L := by norm_num [L]
    exact_mod_cast (lt_of_lt_of_le hLpos hnL)
  have hden : 0 ≤ (1051 : ℝ) * (n : ℝ) := by positivity
  norm_num
  positivity

theorem arcs1050_not_subset_adaptive_at_C :
    ¬ arcs 1050 ⊆ adaptiveArcs C := by
  intro hsub
  have hmem : (1 / (1000000000000000 : ℝ)) ∈ arcs 1050 := by
    refine ⟨by norm_num [unit], 1, by norm_num, 0, by norm_num, by norm_num, ?_⟩
    norm_num [H]
  have had := hsub hmem
  rcases had with ⟨q, a, hq1, hqQ, haq, hcop, hnear⟩
  have hQC : adaptiveQ C = 3721 := by decide
  have hqsmall : q ≤ 3721 := by simpa [hQC] using hqQ
  let z : ℤ := (q : ℤ) - (1000000000000000 : ℤ) * (a : ℤ)
  have hz : z ≠ 0 := by
    intro hz0
    dsimp [z] at hz0
    omega
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hden : (0 : ℝ) < (1000000000000000 : ℝ) * q := by positivity
  have hform : (1 : ℝ) / 1000000000000000 - (a : ℝ) / q =
      (z : ℝ) / ((1000000000000000 : ℝ) * q) := by
    dsimp [z]
    push_cast
    field_simp
  have hlow : (1 : ℝ) / ((1000000000000000 : ℝ) * q) ≤
      |(1 : ℝ) / 1000000000000000 - (a : ℝ) / q| := by
    rw [hform, abs_div, abs_of_pos hden]
    have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
      have hi : (1 : ℤ) ≤ |z| := Int.one_le_abs hz
      exact_mod_cast hi
    exact (div_le_div_iff_of_pos_right hden).mpr hz1
  have hsmall : |(1 : ℝ) / 1000000000000000 - (a : ℝ) / q| ≤
      (adaptiveQ C : ℝ) / ((q : ℝ) * (C : ℝ)) := hnear
  have hcontra : (adaptiveQ C : ℝ) / ((q : ℝ) * (C : ℝ)) <
      (1 : ℝ) / ((1000000000000000 : ℝ) * q) := by
    rw [hQC]
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
    have hCpos : (0 : ℝ) < (C : ℝ) := by norm_num [C]
    field_simp
    norm_num [C]
  linarith





