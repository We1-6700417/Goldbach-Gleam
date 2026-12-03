import VerifiedPrimeCount

namespace VerifiedPrimeCount

private def oddPageWidth : ℕ := 8192

private def oddPage (raw page : ℕ) : ℕ :=
  (raw >>> (oddPageWidth * page)) &&& (2 ^ oddPageWidth - 1)

/-- Check the pages used to look up the odd-prime bits without repeatedly
shifting the entire sieve bitmap. -/
def checkOddPages (pages : Array ℕ) (root raw : ℕ) : Bool :=
  (List.range (((root - 1) / 2 + oddPageWidth - 1) / oddPageWidth)).all fun i =>
    pages[i]?.getD 0 == oddPage raw i

private def oddPageBit (pages : Array ℕ) (i : ℕ) : Bool :=
  (pages[i / oddPageWidth]?.getD 0).testBit (i % oddPageWidth)

private theorem oddPageBit_eq {pages : Array ℕ} {root raw : ℕ}
    (hCheck : checkOddPages pages root raw = true) {i : ℕ} (hi : i < (root - 1) / 2) :
    oddPageBit pages i = raw.testBit i := by
  have hMem : i / oddPageWidth ∈ List.range (((root - 1) / 2 + oddPageWidth - 1) / oddPageWidth) := by
    apply List.mem_range.mpr
    simp only [oddPageWidth] at *
    omega
  have hPage := beq_iff_eq.mp (List.all_eq_true.mp hCheck _ hMem)
  rw [oddPageBit, hPage, oddPage, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  have hMod : i % oddPageWidth < oddPageWidth := Nat.mod_lt _ (by decide)
  rw [decide_eq_true hMod, Bool.and_true, Nat.div_add_mod]

def primeFlagFromPages (pages : Array ℕ) (n : ℕ) : Bool :=
  (n == 2) || (decide (3 ≤ n ∧ n % 2 = 1) && oddPageBit pages ((n - 3) / 2))

/-- A verified sieve bitmap and its checked pages give a prime test up to the sieve root. -/
theorem primeFlagFromPages_spec {pages : Array ℕ} {root raw : ℕ}
    (hBits : smallPrimeBits root = raw) (hCheck : checkOddPages pages root raw = true)
    {n : ℕ} (hn : n ≤ root) : primeFlagFromPages pages n = true ↔ n.Prime := by
  by_cases hn2 : n = 2
  · subst n
    simp [primeFlagFromPages, Nat.prime_two]
  · simp only [primeFlagFromPages, beq_eq_false_iff_ne.mpr hn2, Bool.false_or,
      Bool.and_eq_true, decide_eq_true_eq]
    have hOdd (h : 3 ≤ n ∧ n % 2 = 1) :
        (n - 3) / 2 < (root - 1) / 2 ∧ 3 + 2 * ((n - 3) / 2) = n := by omega
    constructor
    · rintro ⟨h, hBit⟩
      obtain ⟨hi, he⟩ := hOdd h
      rw [oddPageBit_eq hCheck hi, ← hBits, smallPrimeBits_spec, he] at hBit
      exact hBit.2
    · intro hPrime
      have h : 3 ≤ n ∧ n % 2 = 1 := by
        have h2 := hPrime.two_le
        exact ⟨by omega, hPrime.mod_two_eq_one_iff_ne_two.mpr hn2⟩
      obtain ⟨hi, he⟩ := hOdd h
      refine ⟨h, ?_⟩
      rw [oddPageBit_eq hCheck hi, ← hBits, smallPrimeBits_spec, he]
      exact ⟨hi, hPrime⟩

end VerifiedPrimeCount
