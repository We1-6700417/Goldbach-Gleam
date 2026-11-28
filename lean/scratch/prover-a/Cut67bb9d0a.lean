import Mathlib

theorem Cut67bb9d0a
    (h1 : ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1)
    (h2 : ∀ (x1 : ℝ), (30000 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (6 : ℕ) →
      |Chebyshev.theta x1 - x1| ≤ 3.9252 * √x1) :
    ∀ (x1 : ℝ), (30000 : ℝ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) →
      |Chebyshev.theta x1 - x1| ≤ 3.9252 * √x1 := by
  intro x hx0 hx1
  by_cases hx : x ≤ (10 : ℝ) ^ (6 : ℕ)
  · exact h2 x hx0 hx
  · have hx6 : (10 : ℝ) ^ (6 : ℕ) ≤ x := le_of_not_ge hx
    have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx6
    have hx1le : 1 ≤ x := by linarith
    have hx2 : 2 ≤ x := by linarith
    have hs : 0 < √x := Real.sqrt_pos.2 hxpos
    -- 从 a 的 n 次方不超过 x 得到 a 不超过 x 的 n 次根
    have le_root_of_pow_le {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (n : ℕ) (hn : 0 < n)
        (h : a ^ n ≤ x) : a ≤ x ^ ((n : ℝ)⁻¹) := by
      apply (Real.le_rpow_inv_iff_of_pos ha hx (by exact_mod_cast hn)).2
      rwa [Real.rpow_natCast]
    -- 因为 x 至少是 10 的 6 次方，x 的 6 次根至少是 10，立方根至少是 100
    have hroot10 : 10 ≤ x ^ (6 : ℝ)⁻¹ :=
      le_root_of_pow_le (by norm_num) hxpos.le 6 (by decide) hx6
    have hroot100 : 100 ≤ x ^ (3 : ℝ)⁻¹ :=
      le_root_of_pow_le (by norm_num) hxpos.le 3 (by decide) (by nlinarith)
    -- 6 次根乘立方根等于平方根
    have hmul63 : x ^ (6 : ℝ)⁻¹ * x ^ (3 : ℝ)⁻¹ = √x := by
      rw [← Real.rpow_add hxpos, Real.sqrt_eq_rpow, one_div]
      congr 1
      norm_num
    have hdiv3 : x ^ (3 : ℝ)⁻¹ ≤ √x / 10 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10)).2
      have h : x ^ (3 : ℝ)⁻¹ * 10 ≤ x ^ (3 : ℝ)⁻¹ * x ^ (6 : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hroot10 (Real.rpow_nonneg hxpos.le _)
      rw [mul_comm (x ^ (3 : ℝ)⁻¹) (x ^ (6 : ℝ)⁻¹), hmul63] at h
      exact h
    have hdiv6 : x ^ (6 : ℝ)⁻¹ ≤ √x / 100 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).2
      have h : x ^ (6 : ℝ)⁻¹ * 100 ≤ x ^ (6 : ℝ)⁻¹ * x ^ (3 : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hroot100 (Real.rpow_nonneg hxpos.le _)
      rw [hmul63] at h
      exact h
    -- 底数不小于 1 时幂随指数单调，所以 n 越大，x 的 n 次根越小
    have hmono {n : ℕ} (hn : 6 ≤ n) : x ^ (n : ℝ)⁻¹ ≤ x ^ (6 : ℝ)⁻¹ := by
      apply Real.rpow_le_rpow_of_exponent_le hx1le
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le (by exact_mod_cast Nat.pos_of_ne_zero (by omega))
        (by exact_mod_cast hn)
    have hmono3 {n : ℕ} (hn : 3 ≤ n) : x ^ (n : ℝ)⁻¹ ≤ x ^ (3 : ℝ)⁻¹ := by
      apply Real.rpow_le_rpow_of_exponent_le hx1le
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le (by exact_mod_cast Nat.pos_of_ne_zero (by omega))
        (by exact_mod_cast hn)
    -- x 至多是 10 的 10 次方，小于 2 的 35 次方，所以 log x 小于 35 log 2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogx : Real.log x < 35 * Real.log 2 := by
      have hpow : (10 : ℕ) ^ 10 < (2 : ℕ) ^ 35 := by decide
      have hpow' : (10 : ℝ) ^ (10 : ℕ) < (2 : ℝ) ^ (35 : ℕ) := by exact_mod_cast hpow
      calc Real.log x ≤ Real.log ((10 : ℝ) ^ (10 : ℕ)) := Real.log_le_log hxpos hx1
        _ = 10 * Real.log 10 := Real.log_pow _ _
        _ < Real.log ((2 : ℝ) ^ (35 : ℕ)) := Real.log_lt_log (by positivity) hpow'
        _ = 35 * Real.log 2 := Real.log_pow _ _
    -- 所以取整后不超过 34
    have hfloor : ⌊Real.log x / Real.log 2⌋₊ ≤ 34 := by
      have hd : Real.log x / Real.log 2 < 35 := (div_lt_iff₀ hlog2).2 hlogx
      have hf : (⌊Real.log x / Real.log 2⌋₊ : ℝ) ≤ Real.log x / Real.log 2 := Nat.floor_le _
      have hlt : (⌊Real.log x / Real.log 2⌋₊ : ℝ) < 35 := by linarith
      have := Nat.cast_lt.mp hlt
      omega
    -- 把 2 到 34 的和拆成 2 到 5 以及 6 到 34
    have hsplit : Finset.Icc 2 34 = Finset.Icc 2 5 ∪ Finset.Icc 6 34 := by
      ext n
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Icc 2 5) (Finset.Icc 6 34) := by
      apply Finset.disjoint_left.mpr
      intro a ha b hb
      simp only [Finset.mem_Icc] at ha hb
      omega
    have h25 : Finset.Icc 2 5 = ({2, 3, 4, 5} : Finset ℕ) := by
      ext n
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have h4 : x ^ (4 : ℝ)⁻¹ ≤ √x / 10 := hmono3 (by norm_num) |>.trans hdiv3
    have h5 : x ^ (5 : ℝ)⁻¹ ≤ √x / 10 := hmono3 (by norm_num) |>.trans hdiv3
    have hhalf : x ^ (2 : ℝ)⁻¹ = √x := by rw [Real.sqrt_eq_rpow, one_div]
    have hsum : ∑ n ∈ Finset.Icc 2 34, x ^ (n : ℝ)⁻¹ ≤ (159 / 100 : ℝ) * √x := by
      rw [hsplit, Finset.sum_union hdisj, h25]
      have htail : ∑ n ∈ Finset.Icc 6 34, x ^ (n : ℝ)⁻¹ ≤ ∑ _n ∈ Finset.Icc 6 34, √x / 100 :=
        Finset.sum_le_sum fun n hn => hmono (Finset.mem_Icc.mp hn).1
      rw [htail, Finset.sum_const, Finset.card_Icc, smul_eq_mul]
      have hcast : ((34 + 1 - 6 : ℕ) : ℝ) ≤ 29 := by norm_num
      have htail2 : ((34 + 1 - 6 : ℕ) : ℝ) * (√x / 100) ≤ 29 * (√x / 100) := by gcongr
      simp only [Finset.sum_insert, hhalf, hdiv3, h4, h5]
      nlinarith [hs]
    -- ψ 减 θ 等于 2 到 34 上 θ(x 的 n 次根) 的和，每一项不超过 log 4 乘以该根
    have hdecomp : Chebyshev.psi x - Chebyshev.theta x =
        ∑ n ∈ Finset.Icc 2 34, Chebyshev.theta (x ^ (n : ℝ)⁻¹) := by
      have h := Chebyshev.psi_eq_theta_add_sum_theta' hx2 hfloor
      rw [one_div] at h
      linarith
    have hsub : Chebyshev.psi x - Chebyshev.theta x ≤ Real.log 4 * ((159 / 100 : ℝ) * √x) := by
      rw [hdecomp]
      have a1 : ∑ n ∈ Finset.Icc 2 34, Chebyshev.theta (x ^ (n : ℝ)⁻¹) ≤
          ∑ n ∈ Finset.Icc 2 34, Real.log 4 * x ^ (n : ℝ)⁻¹ :=
        Finset.sum_le_sum fun n _ => Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hxpos.le _)
      have a2 : (∑ n ∈ Finset.Icc 2 34, Real.log 4 * x ^ (n : ℝ)⁻¹) =
          Real.log 4 * ∑ n ∈ Finset.Icc 2 34, x ^ (n : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      have a3 : Real.log 4 * ∑ n ∈ Finset.Icc 2 34, x ^ (n : ℝ)⁻¹ ≤
          Real.log 4 * ((159 / 100 : ℝ) * √x) :=
        mul_le_mul_of_nonneg_left hsum (Real.log_nonneg (by norm_num))
      exact (a1.trans_eq a2).trans a3
    -- log 4 小于 1.387
    have hlog4 : Real.log 4 ≤ (1.387 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9]
    -- 合并：θ 减 x 等于 ψ 减 x 再减去 ψ 减 θ，而 ψ 减 θ 非负
    have hθψ : 0 ≤ Chebyshev.psi x - Chebyshev.theta x :=
      sub_nonneg.mpr (Chebyshev.theta_le_psi x)
    have hmain : |Chebyshev.theta x - x| ≤ 0.94 * √x + Real.log 4 * ((159 / 100 : ℝ) * √x) := by
      have e1 : |Chebyshev.theta x - x| =
          |Chebyshev.psi x - x - (Chebyshev.psi x - Chebyshev.theta x)| := by
        congr 1
        ring
      have e2 : |Chebyshev.psi x - x - (Chebyshev.psi x - Chebyshev.theta x)| ≤
          |Chebyshev.psi x - x| + (Chebyshev.psi x - Chebyshev.theta x) := by
        have h := abs_sub (Chebyshev.psi x - x) x (Chebyshev.psi x - Chebyshev.theta x)
        rwa [abs_of_nonneg hθψ]
      exact e1.trans (hmain.trans (le_refl _)) |>.elim
      -- 这一行会被下一行替换
      exact e1.trans (hmain.trans (le_refl _)) |>.elim
    sorry
