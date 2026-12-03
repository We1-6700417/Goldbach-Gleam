import VerifiedPrimeCount
import Mathlib.Data.List.Sort

namespace PackedSieveSeed

open VerifiedPrimeCount SieveImports

def bitIndices : ℕ → ℕ → ℕ → List ℕ
  | 0, base, raw => Bool.rec [] [base] (raw.testBit 0)
  | d + 1, base, raw =>
    Bool.rec
      (let width := (2 : ℕ) ^ d
       bitIndices d base (raw &&& (2 ^ width - 1)) ++
         bitIndices d (base + width) (raw >>> width))
      [] (raw == 0)

theorem mem_bitIndices (d base raw i : ℕ) :
    i ∈ bitIndices d base raw ↔ base ≤ i ∧ i < base + 2 ^ d ∧ raw.testBit (i - base) = true := by
  induction d generalizing base raw i with
  | zero =>
    rw [bitIndices, pow_zero]
    cases hb : raw.testBit 0
    · simp only [List.not_mem_nil, false_iff]
      rintro ⟨h₁, h₂, h₃⟩
      have hdiff : i - base = 0 := by omega
      rw [hdiff, hb] at h₃
      contradiction
    · simp only [List.mem_singleton]
      constructor
      · rintro rfl
        simp [hb]
      · rintro ⟨h₁, h₂, _⟩
        omega
  | succ d ih =>
    rw [bitIndices, pow_succ]
    by_cases hraw : raw = 0
    · simp [hraw]
    · have hb : (raw == 0) = false := Bool.eq_false_iff.mpr fun he => hraw (beq_iff_eq.mp he)
      rw [hb, List.mem_append, ih, ih, Nat.testBit_and,
        Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
      constructor
      · intro h
        rcases h with ⟨h₁, h₂, hbit⟩ | ⟨h₁, h₂, hbit⟩
        · exact ⟨h₁, by omega, (Bool.and_eq_true_iff.mp hbit).1⟩
        · have he : 2 ^ d + (i - (base + 2 ^ d)) = i - base := by omega
          exact ⟨by omega, by omega, he ▸ hbit⟩
      · rintro ⟨h₁, h₂, hbit⟩
        by_cases hlt : i < base + 2 ^ d
        · exact Or.inl ⟨h₁, hlt, Bool.and_eq_true_iff.mpr ⟨hbit, decide_eq_true (by omega)⟩⟩
        · have he : 2 ^ d + (i - (base + 2 ^ d)) = i - base := by omega
          exact Or.inr ⟨by omega, by omega, he.symm ▸ hbit⟩

theorem bitIndices_sorted (d base raw : ℕ) : (bitIndices d base raw).Pairwise (· < ·) := by
  induction d generalizing base raw with
  | zero =>
    rw [bitIndices]
    cases raw.testBit 0 <;> simp
  | succ d ih =>
    rw [bitIndices]
    by_cases hraw : raw = 0
    · simp [hraw]
    · have hb : (raw == 0) = false := Bool.eq_false_iff.mpr fun he => hraw (beq_iff_eq.mp he)
      rw [hb, List.pairwise_append]
      refine ⟨ih _ _, ih _ _, ?_⟩
      intro i hi j hj
      have h₁ := ((mem_bitIndices d _ _ _).mp hi).2.1
      have h₂ := ((mem_bitIndices d _ _ _).mp hj).1
      omega

def primeListPacked (root depth raw : ℕ) : List ℕ :=
  ((bitIndices depth 0 raw).filter fun i => i < (root - 1) / 2).map fun i => 3 + 2 * i

theorem primeListPacked_eq (root depth raw : ℕ) (hd : (root - 1) / 2 ≤ 2 ^ depth) :
    primeListPacked root depth raw = primeListOf root raw := by
  unfold primeListPacked primeListOf
  by_cases hraw : raw = 0
  · subst raw
    have hnil : bitIndices depth 0 0 = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi
      simpa using ((mem_bitIndices depth 0 0 i).mp hi).2.2
    simp [hnil]
  · have hb : (raw == 0) = false := Bool.eq_false_iff.mpr fun he => hraw (beq_iff_eq.mp he)
    rw [hb]
    congr 1
    apply ((bitIndices_sorted depth 0 raw).filter _).eq_of_mem_iff (List.pairwise_lt_range.filter _)
    intro i
    simp only [List.mem_filter, mem_bitIndices, List.mem_range, Nat.zero_le, Nat.zero_add, Nat.sub_zero,
      true_and, decide_eq_true_eq]
    constructor
    · tauto
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨h₁.trans_le hd, h₂⟩, h₁⟩

noncomputable def countPacked (a width logLen root depth raw : ℕ) : ℕ :=
  let bits := primeBitsOf (a + 1) (width / 2) (a + width) (a + width) (primeListPacked root depth raw) []
  swarK (2 ^ logLen) logLen bits 0 &&& (2 ^ (2 ^ logLen) - 1)

theorem countPacked_eq (a width logLen root depth raw : ℕ) (hd : (root - 1) / 2 ≤ 2 ^ depth) :
    countPacked a width logLen root depth raw = countFromMask a width logLen root raw := by
  unfold countPacked countFromMask
  rw [primeListPacked_eq root depth raw hd]

end PackedSieveSeed
