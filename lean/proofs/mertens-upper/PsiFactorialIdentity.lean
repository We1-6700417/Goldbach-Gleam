import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.Chebyshev

namespace MertensPsiFactorial

open Finset
open scoped ArithmeticFunction.Moebius

private theorem sum_divisor_pairs {R : Type*} [AddCommMonoid R]
    (N : ℕ) (f : ℕ → ℕ → R) :
    (∑ n ∈ Ioc 0 N, ∑ ab ∈ n.divisorsAntidiagonal, f ab.1 ab.2) =
      ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 (N / a), f a b := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨x.2.1, x.2.2⟩) (fun x => ⟨x.1 * x.2, (x.1, x.2)⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    obtain ⟨hn, hab⟩ := mem_sigma.mp hx
    obtain ⟨ha, hb⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hab
    have hMul := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have hN := (mem_Ioc.mp hn).2
    have haPos := Nat.pos_of_ne_zero ha
    have hbPos := Nat.pos_of_ne_zero hb
    have hProd : x.2.1 * x.2.2 ≤ N := hMul.le.trans hN
    refine mem_sigma.mpr ⟨mem_Ioc.mpr ⟨haPos, ?_⟩, mem_Ioc.mpr ⟨hbPos, ?_⟩⟩
    · exact (Nat.le_mul_of_pos_right _ hbPos).trans hProd
    · exact (Nat.le_div_iff_mul_le haPos).2 (by simpa only [mul_comm] using hProd)
  · intro x hx
    obtain ⟨ha, hb⟩ := mem_sigma.mp hx
    obtain ⟨haPos, _⟩ := mem_Ioc.mp ha
    obtain ⟨hbPos, hdiv⟩ := mem_Ioc.mp hb
    have hPos := Nat.mul_pos haPos hbPos
    have hN : x.1 * x.2 ≤ N := by
      simpa only [mul_comm] using (Nat.le_div_iff_mul_le haPos).1 hdiv
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hPos, hN⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hPos.ne'⟩⟩
  · intro x hx
    have hMul := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hx).2).1
    rcases x with ⟨n, a, b⟩
    simp only at hMul
    subst n
    rfl
  · intro x _
    rfl

/-- A Chebyshev anchor can be evaluated by a Möbius-weighted sum of log factorials. -/
theorem psi_eq_moebius_log_factorial (N : ℕ) :
    Chebyshev.psi (N : ℝ) =
      ∑ a ∈ Ioc 0 N, ((μ a : ℤ) : ℝ) * Real.log ((N / a).factorial : ℝ) := by
  rw [Chebyshev.psi, Nat.floor_natCast]
  simp_rw [← ArithmeticFunction.moebius_mul_log_eq_vonMangoldt,
    ArithmeticFunction.mul_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.log_apply]
  rw [sum_divisor_pairs N (fun a b => (μ a : ℝ) * Real.log b)]
  simp_rw [← mul_sum, Real.sum_log_eq_log_factorial]

/-- The summatory Möbius function at a natural endpoint. -/
def mertensSum (N : ℕ) : ℤ := ∑ a ∈ Ioc 0 N, μ a

theorem mertensSum_succ (n : ℕ) : mertensSum (n + 1) = mertensSum n + μ (n + 1) := by
  simp only [mertensSum]
  rw [← sum_Ioc_consecutive (fun d => μ d) (Nat.zero_le n) (Nat.le_succ n),
    Nat.Ioc_succ_singleton, sum_singleton]

/-- Summing the smaller quotient values gives a recurrence for the anchor. -/
theorem mertensSum_eq_one_sub_sum (N : ℕ) (hN : 0 < N) :
    mertensSum N = 1 - ∑ d ∈ Ioc 1 N, mertensSum (N / d) := by
  have hAll : (∑ d ∈ Ioc 0 N, mertensSum (N / d)) = 1 := by
    unfold mertensSum
    rw [← sum_divisor_pairs N (fun _ b => μ b)]
    calc
      (∑ n ∈ Ioc 0 N, ∑ ab ∈ n.divisorsAntidiagonal, μ ab.2) =
          ∑ n ∈ Ioc 0 N, (1 : ArithmeticFunction ℤ) n := by
        refine sum_congr rfl fun n _ => ?_
        rw [Nat.sum_divisorsAntidiagonal' (fun _ b => μ b)]
        rw [← ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_zeta_mul_moebius]
      _ = 1 := by
        rw [sum_eq_single 1]
        · simp
        · intro n _ hn
          simp [hn]
        · simp [hN.ne']
  rw [← Finset.sum_Ioc_consecutive (f := fun d => mertensSum (N / d))
    (by decide : (0 : ℕ) ≤ 1) (by omega : 1 ≤ N)] at hAll
  simp at hAll
  omega

theorem quotient_fiber {N q : ℕ} (hq : 0 < q) :
    (Ioc 0 N).filter (fun d => N / d = q) = Ioc (N / (q + 1)) (N / q) := by
  ext d
  simp only [mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨hd, _⟩, heq⟩
    have hLo : N / d < q + 1 := by omega
    have hHi : q ≤ N / d := by omega
    rw [Nat.div_lt_iff_lt_mul hd, mul_comm] at hLo
    rw [Nat.le_div_iff_mul_le hd, mul_comm] at hHi
    exact ⟨(Nat.div_lt_iff_lt_mul (Nat.succ_pos q)).2 hLo,
      (Nat.le_div_iff_mul_le hq).2 hHi⟩
  · rintro ⟨hLo, hHi⟩
    have hd : 0 < d := Nat.zero_lt_of_lt hLo
    have hdN : d ≤ N := hHi.trans (Nat.div_le_self _ _)
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos q), mul_comm] at hLo
    rw [Nat.le_div_iff_mul_le hq, mul_comm] at hHi
    have hlt := (Nat.div_lt_iff_lt_mul hd).2 hLo
    have hle := (Nat.le_div_iff_mul_le hd).2 hHi
    exact ⟨⟨hd, hdN⟩, by omega⟩

/-- The anchor sum only needs distinct values of `N / d` and quotient endpoints. -/
theorem psi_eq_grouped_log_factorial (N : ℕ) :
    Chebyshev.psi (N : ℝ) =
      ∑ q ∈ (Ioc 0 N).image (fun d => N / d),
        ((mertensSum (N / q) - mertensSum (N / (q + 1)) : ℤ) : ℝ) *
          Real.log (q.factorial : ℝ) := by
  rw [psi_eq_moebius_log_factorial]
  rw [← sum_fiberwise_of_maps_to (fun d hd => mem_image_of_mem (fun d => N / d) hd)
    (fun d => (μ d : ℝ) * Real.log ((N / d).factorial : ℝ))]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨d, hd, hdq⟩ := mem_image.mp hq
  obtain ⟨hdPos, hdN⟩ := mem_Ioc.mp hd
  have hqPos : 0 < q := hdq ▸ Nat.div_pos hdN hdPos
  have hFiber := quotient_fiber (N := N) hqPos
  have hSum : (∑ a ∈ Ioc (N / (q + 1)) (N / q), μ a) =
      mertensSum (N / q) - mertensSum (N / (q + 1)) := by
    have hBounds : N / (q + 1) ≤ N / q := by
      have hmem : d ∈ (Ioc 0 N).filter (fun a => N / a = q) := mem_filter.mpr ⟨hd, hdq⟩
      rw [hFiber] at hmem
      exact (mem_Ioc.mp hmem).1.le.trans (mem_Ioc.mp hmem).2
    have h := sum_Ioc_consecutive (fun a => μ a) (Nat.zero_le _) hBounds
    simp only [mertensSum]
    omega
  calc
    (∑ a ∈ (Ioc 0 N).filter (fun d => N / d = q), (μ a : ℝ) *
        Real.log ((N / a).factorial : ℝ)) =
        ∑ a ∈ (Ioc 0 N).filter (fun d => N / d = q), (μ a : ℝ) *
          Real.log (q.factorial : ℝ) := by
      exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
    _ = _ := by rw [hFiber, ← sum_mul, ← Int.cast_sum, hSum]

end MertensPsiFactorial
