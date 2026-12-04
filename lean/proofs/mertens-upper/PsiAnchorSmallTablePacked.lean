import PsiAnchorSmallTable

namespace MertensPsiFactorial

open Finset
open scoped ArithmeticFunction.Moebius

private def countBits64 (bits : ℕ) : ℕ :=
  let pairs := bits - ((bits >>> 1) &&& 0x5555555555555555)
  let nibbles := (pairs &&& 0x3333333333333333) + ((pairs >>> 2) &&& 0x3333333333333333)
  let bytes := (nibbles + (nibbles >>> 4)) &&& 0x0f0f0f0f0f0f0f0f
  ((bytes * 0x0101010101010101) >>> 56) &&& 0xff

private def packedMertensBand (pages : ℕ → ℕ) (n : ℕ) : ℕ :=
  pages (n / 1024) >>> (144 * ((n / 64) % 16))

/-- Each band stores a signed prefix followed by positive and negative increment masks.
One page stores 1024 increments in 2304 bits. The recurrence checks the decoded values. -/
def packedMertensTritsEntry (pages : ℕ → ℕ) (n : ℕ) : ℤ :=
  let band := packedMertensBand pages n
  let mask := (1 <<< (n % 64)) - 1
  let positive := countBits64 ((band >>> 16) &&& mask)
  let negative := countBits64 ((band >>> 80) &&& mask)
  ((band &&& 0xffff : ℕ) : ℤ) - 32768 + positive - negative

/-- Read increment `n` directly from the same band encoding. -/
def packedMertensTritsWeight (pages : ℕ → ℕ) (n : ℕ) : ℤ :=
  if n = 0 then 0 else
    let previous := n - 1
    let band := packedMertensBand pages previous
    let offset := previous % 64
    (if band.testBit (16 + offset) then 1 else 0) - (if band.testBit (80 + offset) then 1 else 0)

private def compactSample (i : ℕ) : ℕ :=
  if i = 0 then 0x17ffe400335710104616606644200747212117fff141047107045145623442067023062218000 else 0

private theorem compactWeightsChecked : (List.range 130).all
    (fun n => packedMertensTritsWeight compactSample n == moebiusReplay n) = true := by
  decide +kernel

private theorem compactWeightsExact {n : ℕ} (hn : n ≤ 129) :
    packedMertensTritsWeight compactSample n = μ n := by
  rw [← moebiusReplay_eq]
  exact beq_iff_eq.mp (List.all_eq_true.mp compactWeightsChecked n (List.mem_range.mpr (by omega)))

private theorem compactSampleChecked : checkMertensSteps (packedMertensTritsWeight compactSample)
    (packedMertensTritsEntry compactSample) 0 129 = true := by
  decide +kernel

/-- The checked prefix includes both sides of two packed-band boundaries. -/
theorem compact_mertens_sample {n : ℕ} (hn : n ≤ 129) :
    packedMertensTritsEntry compactSample n = mertensSum n := by
  have hZero : packedMertensTritsEntry compactSample 0 = 0 := by decide +kernel
  exact mertens_eq_of_checked_steps _ _ (by simpa [mertensSum] using hZero)
    (fun _ h => compactWeightsExact (mem_Ioc.mp h).2) compactSampleChecked n (Nat.zero_le n) hn

#print axioms compact_mertens_sample

end MertensPsiFactorial
