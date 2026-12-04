import PsiAnchorMertens
import PsiMobiusReplay

namespace MertensPsiFactorial

open Finset
open scoped ArithmeticFunction.Moebius

/-- Read a signed fixed-width entry from a page of ordinary natural-number literals. -/
def packedMertensEntry (pages : ℕ → ℕ) (width slots n : ℕ) : ℤ :=
  let page := pages (n / slots)
  let value := (page >>> (width * (n % slots))) &&& (2 ^ width - 1)
  (value : ℤ) - (2 ^ (width - 1) : ℕ)

/-- A base-table slice checks the Möbius increments. The initial value is checked separately. -/
def checkMertensSteps (weight table : ℕ → ℤ) (lo hi : ℕ) : Bool :=
  (List.range' (lo + 1) (hi - lo)).all fun n => table n == table (n - 1) + weight n

theorem checkMertensSteps_join (weight table : ℕ → ℤ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (checkMertensSteps weight table a b && checkMertensSteps weight table b c) =
      checkMertensSteps weight table a c := by
  have hLen : c - a = b - a + (c - b) := by omega
  have hStart : a + 1 + (b - a) = b + 1 := by omega
  have hRange : List.range' (a + 1) (c - a) =
      List.range' (a + 1) (b - a) ++ List.range' (b + 1) (c - b) := by
    rw [hLen, ← List.range'_append, Nat.one_mul, hStart]
  simp only [checkMertensSteps, hRange, List.all_append]

theorem mertens_eq_of_checked_steps (weight table : ℕ → ℤ) {lo hi : ℕ}
    (hStart : table lo = mertensSum lo)
    (hWeight : ∀ n ∈ Ioc lo hi, weight n = μ n)
    (hCheck : checkMertensSteps weight table lo hi = true) :
    ∀ n, lo ≤ n → n ≤ hi → table n = mertensSum n := by
  intro n
  induction n with
  | zero =>
    intro hn _
    rw [Nat.eq_zero_of_le_zero hn] at hStart
    exact hStart
  | succ n ih =>
    intro hn hHi
    by_cases hEqual : lo = n + 1
    · rwa [hEqual] at hStart
    have hMem : n + 1 ∈ List.range' (lo + 1) (hi - lo) :=
      List.mem_range'_1.mpr ⟨by omega, by omega⟩
    have hStep := beq_iff_eq.mp (List.all_eq_true.mp hCheck _ hMem)
    rw [mertensSum_succ, hStep, Nat.add_sub_cancel, ih (by omega) (by omega),
      hWeight _ (mem_Ioc.mpr ⟨by omega, hHi⟩)]

private def sumMertensWindow (f : ℕ → ℤ) (lo hi : ℕ) : ℤ :=
  ((List.range' (lo + 1) (hi - lo)).map f).sum

private theorem sumMertensWindow_eq (f : ℕ → ℤ) (lo hi : ℕ) :
    sumMertensWindow f lo hi = ∑ i ∈ Ioc lo hi, f i := by
  rw [Nat.Ioc_eq_range', sumMertensWindow]
  rfl

/-- The hyperbola recurrence checks each direct Mertens lookup and each short
Möbius term once. The split can be tuned to the relative cost of the two lookups. -/
def mertensSplitRecurrence (weight table : ℕ → ℤ) (n k : ℕ) : ℤ :=
  1 - sumMertensWindow (fun d => table (n / d)) 1 k -
    sumMertensWindow (fun q => if weight q = 0 then 0 else (n / q - k : ℕ) * weight q)
      0 (n / (k + 1))

private theorem mertens_recurrence_tail (n k : ℕ) :
    (∑ d ∈ Ioc k n, mertensSum (n / d)) =
      ∑ q ∈ Ioc 0 (n / (k + 1)), (n / q - k : ℕ) * μ q := by
  unfold mertensSum
  calc
    (∑ d ∈ Ioc k n, ∑ q ∈ Ioc 0 (n / d), μ q) =
        ∑ d ∈ Ioc k n, ∑ q ∈ Ioc 0 (n / (k + 1)), if q ≤ n / d then μ q else 0 := by
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter]
      congr 1
      ext q
      have hDiv := Nat.div_le_div_left (show k + 1 ≤ d by have := (mem_Ioc.mp hd).1; omega)
        (Nat.succ_pos k) (a := n)
      simp only [mem_Ioc, mem_filter]
      omega
    _ = ∑ q ∈ Ioc 0 (n / (k + 1)), (n / q - k : ℕ) * μ q := by
      rw [sum_comm]
      refine sum_congr rfl fun q hq => ?_
      rw [← sum_filter]
      have hFilter : (Ioc k n).filter (fun d => q ≤ n / d) = Ioc k (n / q) := by
        ext d
        simp only [mem_filter, mem_Ioc]
        have hqn := (mem_Ioc.mp hq).1
        constructor
        · rintro ⟨⟨hkd, _⟩, hqnd⟩
          refine ⟨hkd, (Nat.le_div_iff_mul_le hqn).2 ?_⟩
          simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by omega : 0 < d)).1 hqnd
        · rintro ⟨hkd, hdn⟩
          refine ⟨⟨hkd, hdn.trans (Nat.div_le_self ..)⟩, (Nat.le_div_iff_mul_le (by omega)).2 ?_⟩
          simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hqn).1 hdn
      rw [hFilter, sum_const, Nat.card_Ioc, nsmul_eq_mul]

theorem mertensSplitRecurrence_eq (weight table : ℕ → ℤ) {n k : ℕ} (hK : 1 ≤ k) (hKn : k ≤ n)
    (hWeight : ∀ q ∈ Ioc 0 (n / (k + 1)), weight q = μ q)
    (hTable : ∀ d ∈ Ioc 1 k, table (n / d) = mertensSum (n / d)) :
    mertensSplitRecurrence weight table n k = mertensSum n := by
  rw [mertensSplitRecurrence, sumMertensWindow_eq, sumMertensWindow_eq,
    mertensSum_eq_one_sub_sum n (by omega),
    ← sum_Ioc_consecutive (fun d => mertensSum (n / d)) hK hKn,
    mertens_recurrence_tail, ← sub_sub]
  congr 1
  · congr 1
    exact sum_congr rfl hTable
  · refine sum_congr rfl fun q hq => ?_
    rw [hWeight q hq]
    split <;> simp [*]

/-- Check selected divisor indices for the quotient recurrence. -/
def checkMertensQuotients (N : ℕ) (weight table : ℕ → ℤ) (lo hi : ℕ) : Bool :=
  (List.range' lo (hi + 1 - lo)).all fun d =>
    let n := N / d
    table n == mertensSplitRecurrence weight table n n.sqrt

theorem checkMertensQuotients_join (N : ℕ) (weight table : ℕ → ℤ) {a b c : ℕ}
    (hab : a ≤ b + 1) (hbc : b ≤ c) :
    (checkMertensQuotients N weight table a b && checkMertensQuotients N weight table (b + 1) c) =
      checkMertensQuotients N weight table a c := by
  have hLen : c + 1 - a = (b + 1 - a) + (c + 1 - (b + 1)) := by omega
  have hStart : a + (b + 1 - a) = b + 1 := by omega
  have hRange : List.range' a (c + 1 - a) =
      List.range' a (b + 1 - a) ++ List.range' (b + 1) (c + 1 - (b + 1)) := by
    rw [hLen, ← List.range'_append, Nat.one_mul, hStart]
  simp only [checkMertensQuotients, hRange, List.all_append]

/-- Descending divisor indices form a closed dependency set for all remaining
recurrence rows. The index 1 can be omitted for the partially summed anchor. -/
theorem mertens_eq_of_checked_quotients (N cutoff lo : ℕ) (weight table : ℕ → ℤ)
    (hLo : 0 < lo) (hWeight : ∀ q ≤ N.sqrt, weight q = μ q)
    (hBase : ∀ n ≤ cutoff, table n = mertensSum n)
    (hCheck : checkMertensQuotients N weight table lo (N / (cutoff + 1)) = true) :
    ∀ d, lo ≤ d → table (N / d) = mertensSum (N / d) := by
  suffices h : ∀ n, (∃ d ≥ lo, n = N / d) → table n = mertensSum n by
    intro d hd
    exact h _ ⟨d, hd, rfl⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro ⟨d, hd, rfl⟩
    by_cases hSmall : N / d ≤ cutoff
    · exact hBase _ hSmall
    have hD : 0 < d := hLo.trans_le hd
    have hN : 0 < N / d := by omega
    have hDmax : d ≤ N / (cutoff + 1) := by
      apply (Nat.le_div_iff_mul_le (Nat.succ_pos cutoff)).2
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hD).1 (show cutoff + 1 ≤ N / d by omega)
    have hMem : d ∈ List.range' lo (N / (cutoff + 1) + 1 - lo) :=
      List.mem_range'_1.mpr ⟨hd, by omega⟩
    rw [beq_iff_eq.mp (List.all_eq_true.mp hCheck d hMem)]
    apply mertensSplitRecurrence_eq weight table (Nat.sqrt_pos.2 hN) (Nat.sqrt_le_self _)
    · intro q hq
      apply hWeight
      exact (mem_Ioc.mp hq).2.trans ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).2
        (Nat.lt_succ_sqrt (N / d)) |> Nat.le_of_lt_succ) |>.trans
          (Nat.sqrt_le_sqrt (Nat.div_le_self ..))
    · intro j hj
      have hj' := (mem_Ioc.mp hj).1
      exact ih _ (Nat.div_lt_self hN hj')
        ⟨d * j, hd.trans (Nat.le_mul_of_pos_right _ (by omega)), Nat.div_div_eq_div_mul N d j⟩

end MertensPsiFactorial
