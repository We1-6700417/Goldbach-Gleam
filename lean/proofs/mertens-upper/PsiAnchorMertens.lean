import PsiAnchorQuotients
import PsiFactorialIdentity

namespace MertensPsiFactorial

open Finset
open scoped ArithmeticFunction.Moebius

private def recurrenceTerm (n : ℕ) (table : ℕ → ℤ) (q : ℕ) : ℤ :=
  if q = n then 0 else ((n / q - n / (q + 1) : ℕ) : ℤ) * table q

/-- Group the Mertens recurrence by distinct quotients and omit divisor 1. -/
def groupedRecurrence (n : ℕ) (table : ℕ → ℤ) : ℤ :=
  1 - ((∑ q ∈ Ioc 0 n.sqrt, recurrenceTerm n table q) +
    ∑ d ∈ Ioc 0 (n / (n.sqrt + 1)), recurrenceTerm n table (n / d))

private theorem groupedRecurrence_eq (n : ℕ) (hn : 0 < n) (table : ℕ → ℤ) :
    groupedRecurrence n table = 1 - ∑ d ∈ Ioc 1 n, table (n / d) := by
  unfold groupedRecurrence
  rw [← sum_distinct_quotients]
  congr 1
  let f : ℕ → ℤ := fun d => if d = 1 then 0 else table (n / d)
  have hSum : (∑ d ∈ Ioc 0 n, f d) = ∑ d ∈ Ioc 1 n, table (n / d) := by
    rw [← sum_Ioc_consecutive f (by decide : (0 : ℕ) ≤ 1) (by omega : 1 ≤ n)]
    have hOne : (Ioc (0 : ℕ) 1) = {1} := by decide
    have hfOne : f 1 = 0 := by simp [f]
    rw [hOne, sum_singleton, hfOne, zero_add]
    exact sum_congr rfl fun d hd => ite_eq_right (by have := (mem_Ioc.mp hd).1; omega)
  rw [← hSum, ← sum_fiberwise_of_maps_to
    (fun d hd => mem_image_of_mem (fun d => n / d) hd) f]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨d, hd, hdq⟩ := mem_image.mp hq
  obtain ⟨hd0, hdn⟩ := mem_Ioc.mp hd
  have hq0 := hdq ▸ Nat.div_pos hdn hd0
  by_cases hqn : q = n
  · rw [hqn, recurrenceTerm, ite_eq_left rfl, quotient_fiber hn, Nat.div_eq_of_lt (by omega : n < n + 1),
      Nat.div_self hn, show Ioc (0 : ℕ) 1 = {1} by decide, sum_singleton]
    simp [f]
  · rw [recurrenceTerm, ite_eq_right hqn]
    have hConst : (∑ a ∈ (Ioc 0 n).filter (fun d => n / d = q), f a) =
        ∑ _ ∈ (Ioc 0 n).filter (fun d => n / d = q), table q := by
      apply sum_congr rfl
      intro a ha
      have hq' := (mem_filter.mp ha).2
      have ha' : a ≠ 1 := by
        intro h
        apply hqn
        simpa [h] using hq'.symm
      simp [f, ha', hq']
    rw [hConst, quotient_fiber hq0, sum_const, Nat.card_Ioc, nsmul_eq_mul]

theorem mertensSum_eq_groupedRecurrence (n : ℕ) (hn : 0 < n) :
    mertensSum n = groupedRecurrence n mertensSum := by
  rw [groupedRecurrence_eq n hn]
  exact mertensSum_eq_one_sub_sum n hn

/-- A checked base table and checked recurrence values determine the exact
Mertens function on every quotient used by the Chebyshev anchor. -/
theorem table_correct_on_quotients (N cutoff : ℕ) (table : ℕ → ℤ)
    (hBase : ∀ n ≤ cutoff, table n = mertensSum n)
    (hRec : ∀ d : ℕ, 0 < d → cutoff < N / d → table (N / d) = groupedRecurrence (N / d) table) :
    ∀ d : ℕ, 0 < d → table (N / d) = mertensSum (N / d) := by
  suffices h : ∀ n : ℕ, (∃ d > 0, n = N / d) → table n = mertensSum n by
    intro d hd
    exact h (N / d) ⟨d, hd, rfl⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro ⟨d, hd, rfl⟩
    by_cases hSmall : N / d ≤ cutoff
    · exact hBase _ hSmall
    · have hBig : cutoff < N / d := by omega
      have hn : 0 < N / d := by omega
      rw [hRec d hd hBig, mertensSum_eq_groupedRecurrence _ hn,
        groupedRecurrence_eq _ hn, groupedRecurrence_eq _ hn]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have hj1 := (mem_Ioc.mp hj).1
      exact ih _ (Nat.div_lt_self hn hj1)
        ⟨d * j, by positivity, Nat.div_div_eq_div_mul N d j⟩

/-- Check only the divisor indices whose quotients exceed the base-table cutoff. -/
def checkLargeQuotients (N cutoff : ℕ) (table : ℕ → ℤ) : Bool :=
  (List.range' 1 (N / (cutoff + 1))).all fun d =>
    table (N / d) == groupedRecurrence (N / d) table

theorem table_correct_of_checkLarge (N cutoff : ℕ) (table : ℕ → ℤ)
    (hBase : ∀ n ≤ cutoff, table n = mertensSum n)
    (hCheck : checkLargeQuotients N cutoff table = true) :
    ∀ d : ℕ, 0 < d → table (N / d) = mertensSum (N / d) := by
  apply table_correct_on_quotients N cutoff table hBase
  intro d hd hq
  have hMul := (Nat.le_div_iff_mul_le hd).1 (show cutoff + 1 ≤ N / d by omega)
  rw [Nat.mul_comm] at hMul
  have hd' : d ≤ N / (cutoff + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2 hMul
  have hMem : d ∈ List.range' 1 (N / (cutoff + 1)) := by
    rw [List.mem_range']
    exact ⟨d - 1, by omega, by simp; omega⟩
  exact beq_iff_eq.mp (List.all_eq_true.mp hCheck d hMem)

/-- Verify a base table by inspecting each Möbius value once. -/
def checkMertensBase (cutoff : ℕ) (table : ℕ → ℤ) : Bool :=
  (table 0 == 0) && (List.range' 1 cutoff).all fun n => table n == table (n - 1) + μ n

theorem base_correct_of_check (cutoff : ℕ) (table : ℕ → ℤ)
    (hCheck : checkMertensBase cutoff table = true) :
    ∀ n ≤ cutoff, table n = mertensSum n := by
  obtain ⟨hZero, hChecks⟩ := Bool.and_eq_true_iff.mp hCheck
  intro n
  induction n with
  | zero =>
    intro _
    simpa [mertensSum] using (beq_iff_eq.mp hZero : table 0 = 0)
  | succ n ih =>
    intro hnc
    have hMem : n + 1 ∈ List.range' 1 cutoff := by
      rw [List.mem_range']
      exact ⟨n, by omega, by simp [Nat.add_comm]⟩
    have hStep : table (n + 1) = table n + μ (n + 1) := by
      simpa only [Nat.add_sub_cancel] using (beq_iff_eq.mp (List.all_eq_true.mp hChecks _ hMem) :
        table (n + 1) = table ((n + 1) - 1) + μ (n + 1))
    rw [hStep, ih (Nat.le_of_succ_le hnc), mertensSum, mertensSum]
    rw [← sum_Ioc_consecutive (fun d => μ d) (Nat.zero_le n) (Nat.le_succ n),
      Nat.Ioc_succ_singleton, sum_singleton]

end MertensPsiFactorial
