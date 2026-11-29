import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.DenselyOrdered

namespace Goldbach

/-- The upper error bound on a real interval with natural endpoints can be checked at integers. -/
theorem psi_upper_error_iff_at_nats {a b : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    (∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) → Chebyshev.psi x - x ≤ c * √x) ↔
      ∀ n : ℕ, a ≤ n → n ≤ b → Chebyshev.psi (n : ℝ) - (n : ℝ) ≤ c * √(n : ℝ) := by
  constructor
  · intro h n han hnb
    exact h n (by exact_mod_cast han) (by exact_mod_cast hnb)
  · intro h x hax hxb
    have hx0 : 0 ≤ x := (Nat.cast_nonneg a).trans hax
    have hn := h ⌊x⌋₊ (Nat.le_floor hax) (Nat.floor_le_of_le hxb)
    have hfloor : (↑⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
    rw [Chebyshev.psi_eq_psi_coe_floor]
    have hsqrt := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfloor) hc
    linarith

private theorem sub_mul_sqrt_mono {x y c : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (hc : c ≤ 2) : x - c * √x ≤ y - c * √y := by
  have hx0 : 0 ≤ x := by linarith
  have hx' : 1 ≤ √x := by simpa using Real.sqrt_le_sqrt hx
  have hsq : √x ≤ √y := Real.sqrt_le_sqrt hxy
  have hsum : 0 ≤ √y + √x - c := by linarith
  have hprod := mul_nonneg hsum (sub_nonneg.mpr hsq)
  nlinarith [Real.sq_sqrt hx0, Real.sq_sqrt (hx0.trans hxy)]

/-- The lower error bound is determined by the left limits at successive integers.
The final integer is covered by monotonicity of `Chebyshev.psi`. -/
theorem psi_lower_error_iff_at_left_limits {a b : ℕ} {c : ℝ} (ha : 1 ≤ a)
    (hab : a < b) (hc : c ≤ 2) :
    (∀ x : ℝ, (a : ℝ) ≤ x → x ≤ (b : ℝ) → x - Chebyshev.psi x ≤ c * √x) ↔
      ∀ n : ℕ, a ≤ n → n < b → ((n : ℝ) + 1) - Chebyshev.psi (n : ℝ) ≤
        c * √((n : ℝ) + 1) := by
  constructor
  · intro h n han hnb
    have hnq : (n : ℝ) < (n : ℝ) + 1 := by linarith
    have hqb : (n : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hnb
    have hsub : Set.Ico (n : ℝ) ((n : ℝ) + 1) ⊆
        {y : ℝ | y - Chebyshev.psi (n : ℝ) ≤ c * √y} := by
      intro y hy
      have hy0 : 0 ≤ y := (Nat.cast_nonneg n).trans hy.1
      have hfloor : ⌊y⌋₊ = n := (Nat.floor_eq_iff hy0).2 hy
      have hay : (a : ℝ) ≤ y := (by exact_mod_cast han : (a : ℝ) ≤ n).trans hy.1
      have hyb : y ≤ (b : ℝ) := hy.2.le.trans hqb
      specialize h y hay hyb
      rwa [Chebyshev.psi_eq_psi_coe_floor, hfloor] at h
    have hclosed : IsClosed {y : ℝ | y - Chebyshev.psi (n : ℝ) ≤ c * √y} :=
      isClosed_le (continuous_id.sub continuous_const) (continuous_const.mul Real.continuous_sqrt)
    have hq : (n : ℝ) + 1 ∈ closure (Set.Ico (n : ℝ) ((n : ℝ) + 1)) := by
      rw [closure_Ico hnq.ne]
      exact ⟨hnq.le, le_rfl⟩
    exact hclosed.closure_subset_iff.mpr hsub hq
  · intro h x hax hxb
    rcases hxb.lt_or_eq with hxb | rfl
    · have hx1 : 1 ≤ x := (by exact_mod_cast ha : (1 : ℝ) ≤ a).trans hax
      have hfloor : ⌊x⌋₊ < b := (Nat.floor_lt (by linarith)).mpr hxb
      have hn := h ⌊x⌋₊ (Nat.le_floor hax) hfloor
      have hmon := sub_mul_sqrt_mono hx1 (Nat.lt_floor_add_one x).le hc
      rw [Chebyshev.psi_eq_psi_coe_floor]
      linarith
    · have hsucc : (↑(b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by
        exact_mod_cast (show b - 1 + 1 = b by omega)
      have hn := h (b - 1) (by omega) (by omega)
      rw [hsucc] at hn
      have hpsi := Chebyshev.psi_mono
        (by exact_mod_cast Nat.sub_le b 1 : (↑(b - 1 : ℕ) : ℝ) ≤ (b : ℝ))
      linarith

end Goldbach
