import VerifiedPrimeCount

namespace PsiLeftWitnessSieve

open Finset SieveImports VerifiedPrimeCount

/-- Decode a word of positive radix digits. The zero word ends the sequence. -/
private def unpackWord (radix : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, word =>
    bif word == 0 then []
    else (word % radix - 1) :: unpackWord radix fuel (word / radix)

def divisorsFromWords (digitBits : ℕ) (words : List ℕ) : List ℕ :=
  words.flatMap (unpackWord (2 ^ digitBits) 64)

/-- Each entry supplies the odd divisor `3 + 2 * d`. A partial certificate
    is valid, since a divisor can only mark composite candidates. -/
noncomputable def witnessMarks (lo len : ℕ) (divisors : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) id
    (fun d _ next acc =>
      let updated := acc ||| combK lo len (3 + 2 * d)
      bif updated == 0 then next 0 else next updated)
    divisors

private theorem witnessMarks_cons (lo len d acc : ℕ) (ds : List ℕ) :
    witnessMarks lo len (d :: ds) acc = witnessMarks lo len ds (acc ||| combK lo len (3 + 2 * d)) := by
  let updated := acc ||| combK lo len (3 + 2 * d)
  change (bif updated == 0 then witnessMarks lo len ds 0 else witnessMarks lo len ds updated) = _
  by_cases h : updated = 0
  · rw [show (updated == 0) = true from beq_iff_eq.mpr h, Bool.cond_true, ← show
      witnessMarks lo len ds updated = witnessMarks lo len ds 0 from congrArg _ h]
  · rw [show (updated == 0) = false from Bool.eq_false_iff.mpr fun he => h (beq_iff_eq.mp he)]
    rfl

private theorem testBit_witnessMarks (lo len : ℕ) (divisors : List ℕ) (acc i : ℕ) :
    (witnessMarks lo len divisors acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ d ∈ divisors, (combK lo len (3 + 2 * d)).testBit i = true := by
  induction divisors generalizing acc with
  | nil => simp [witnessMarks]
  | cons d ds ih =>
    rw [witnessMarks_cons, ih, Nat.testBit_or, Bool.or_eq_true]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

private theorem prime_unmarked {lo len i : ℕ} (hlo : lo % 2 = 1) (hi : i < len)
    (hp : (lo + 2 * i).Prime) (divisors : List ℕ) :
    (witnessMarks lo len divisors 0).testBit i = false := by
  apply Bool.eq_false_iff.mpr
  intro marked
  have hmarks := (testBit_witnessMarks lo len divisors 0 i).mp marked
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or] at hmarks
  obtain ⟨d, _, hd⟩ := hmarks
  let p := 3 + 2 * d
  have hpos : 0 < p := by dsimp [p]; omega
  have hodd : p % 2 = 1 := by dsimp [p]; omega
  have h := (startPos_spec hlo hodd i).mpr ((combK_testBit hpos hi).mp hd)
  rcases hp.eq_one_or_self_of_dvd p h.1 with hp1 | hpn
  · dsimp [p] at hp1
    omega
  · have hp1 : 1 < p := by dsimp [p]; omega
    have hstrict := Nat.mul_lt_mul_of_pos_left hp1 hpos
    rw [Nat.mul_one] at hstrict
    have hle := h.2.trans_eq hpn.symm
    exact (Nat.not_lt_of_ge hle) hstrict

private noncomputable def survivorBits (a width : ℕ) (divisors : List ℕ) : ℕ :=
  let mask := 2 ^ (width / 2) - 1
  mask ^^^ (witnessMarks (a + 1) (width / 2) divisors 0 &&& mask)

noncomputable def count (a width logLen : ℕ) (divisors : List ℕ) : ℕ :=
  swarK (2 ^ logLen) logLen (survivorBits a width divisors) 0 &&& (2 ^ (2 ^ logLen) - 1)

/-- The replay gives an upper bound even if the supplied divisor list omits factors. -/
theorem primeCard_le_count (a width logLen : ℕ) (divisors : List ℕ)
    (ha : 2 ≤ a) (ha_even : a % 2 = 0) (hw_even : width % 2 = 0)
    (hwidth : width / 2 ≤ 2 ^ logLen) :
    ((Ioc a (a + width)).filter Nat.Prime).card ≤ count a width logLen divisors := by
  rw [← intervalCount_spec a width logLen (a + width).sqrt ha ha_even le_rfl hw_even hwidth]
  have hf (bits : ℕ) := swarK_block (2 ^ logLen) bits logLen 0 (by simp)
  simp only [Nat.mul_zero, Nat.shiftRight_zero] at hf
  unfold intervalCount count
  rw [hf, hf]
  unfold cnt
  apply Finset.sum_le_sum
  intro i _
  simp only [zero_add]
  cases hp : (intervalPrimeBits a width (a + width).sqrt).testBit i with
  | false => simp
  | true =>
    obtain ⟨hi, hprime⟩ := (intervalPrimeBits_spec a width (a + width).sqrt i ha ha_even le_rfl).mp hp
    change true.toNat ≤
      (((2 ^ (width / 2) - 1) ^^^
        (witnessMarks (a + 1) (width / 2) divisors 0 &&& (2 ^ (width / 2) - 1))).testBit i).toNat
    have hm := prime_unmarked (show (a + 1) % 2 = 1 by omega) hi hprime divisors
    simp [Nat.testBit_xor, hm, hi]

/-- Add certified upper bounds for adjacent half-open intervals. -/
theorem primeCard_le_add {a b c u v : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ((Ioc a b).filter Nat.Prime).card ≤ u)
    (h2 : ((Ioc b c).filter Nat.Prime).card ≤ v) :
    ((Ioc a c).filter Nat.Prime).card ≤ u + v := by
  have hUnion : (Ioc a b).filter Nat.Prime ∪ (Ioc b c).filter Nat.Prime =
      (Ioc a c).filter Nat.Prime := by
    ext p
    simp only [mem_union, mem_filter, mem_Ioc]
    by_cases hp : p.Prime
    · simp only [hp, and_true]
      omega
    · simp [hp]
  have hDisj : Disjoint ((Ioc a b).filter Nat.Prime) ((Ioc b c).filter Nat.Prime) := by
    simp only [Finset.disjoint_left, mem_filter, mem_Ioc]
    omega
  rw [← hUnion, card_union_of_disjoint hDisj]
  exact Nat.add_le_add h1 h2

end PsiLeftWitnessSieve
