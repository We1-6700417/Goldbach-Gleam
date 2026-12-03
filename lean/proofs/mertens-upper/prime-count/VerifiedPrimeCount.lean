import SieveImports

namespace VerifiedPrimeCount

open Finset SieveImports

def oddRange (root : ℕ) : List ℕ := List.range' 3 ((root - 1) / 2) 2

theorem mem_oddRange {root p : ℕ} : p ∈ oddRange root ↔ 3 ≤ p ∧ p ≤ root ∧ p % 2 = 1 := by
  unfold oddRange
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨_, _, _⟩
    exact ⟨(p - 3) / 2, by omega, by omega⟩

noncomputable def smallPrimeBits (root : ℕ) : ℕ :=
  primeBitsOf 3 ((root - 1) / 2) root root (oddRange root.sqrt) []

theorem smallPrimeBits_spec (root i : ℕ) :
    (smallPrimeBits root).testBit i = true ↔ i < (root - 1) / 2 ∧ (3 + 2 * i).Prime := by
  apply primeBitsOf_testBit
  · exact List.pairwise_lt_range' 2 (by decide)
  · intro d hd
    have hm := mem_oddRange.mp hd
    exact ⟨hm.2.2, hm.1⟩
  · intro p hp hpodd hpsq
    have hp2 := hp.two_le
    exact mem_oddRange.mpr ⟨by omega, Nat.le_sqrt.2 hpsq, hpodd⟩
  · decide
  · decide
  · intro j hj
    omega

def primeListOf (root raw : ℕ) : List ℕ :=
  Bool.rec (((List.range ((root - 1) / 2)).filter fun i => raw.testBit i).map fun i => 3 + 2 * i)
    [] (raw == 0)

noncomputable def divisorList (root : ℕ) : List ℕ := primeListOf root (smallPrimeBits root)

theorem divisorList_eq (root : ℕ) : divisorList root =
    (((List.range ((root - 1) / 2)).filter fun i => (smallPrimeBits root).testBit i).map fun i => 3 + 2 * i) := by
  unfold divisorList primeListOf
  by_cases h : smallPrimeBits root = 0
  · simp [h]
  · have hb : (smallPrimeBits root == 0) = false :=
      Bool.eq_false_iff.mpr fun he => h (beq_iff_eq.mp he)
    simp [hb]

theorem divisorList_sorted (root : ℕ) : (divisorList root).Pairwise (· < ·) := by
  rw [divisorList_eq, List.pairwise_map]
  exact (List.pairwise_lt_range.filter _).imp (by intro a b h; omega)

theorem divisorList_spec {root p : ℕ} : p ∈ divisorList root ↔ p.Prime ∧ p % 2 = 1 ∧ p ≤ root := by
  rw [divisorList_eq, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hL, hp⟩ := (smallPrimeBits_spec root i).mp (List.mem_filter.mp hi).2
    exact ⟨hp, by omega, by omega⟩
  · rintro ⟨hp, hpodd, hroot⟩
    have hp2 := hp.two_le
    let i := (p - 3) / 2
    have heq : 3 + 2 * i = p := by dsimp [i]; omega
    have hi : i < (root - 1) / 2 := by omega
    have hbit := (smallPrimeBits_spec root i).2 ⟨hi, heq.symm ▸ hp⟩
    exact ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, hbit⟩, heq⟩

noncomputable def intervalPrimeBits (a width root : ℕ) : ℕ :=
  primeBitsOf (a + 1) (width / 2) (a + width) (a + width) (divisorList root) []

theorem intervalPrimeBits_spec (a width root i : ℕ) (ha : 2 ≤ a) (ha_even : a % 2 = 0)
    (hroot : (a + width).sqrt ≤ root) :
    (intervalPrimeBits a width root).testBit i = true ↔ i < width / 2 ∧ (a + 1 + 2 * i).Prime := by
  apply primeBitsOf_testBit
  · exact divisorList_sorted _
  · intro p hp
    have ⟨hprime, hodd, _⟩ := divisorList_spec.mp hp
    have hp2 := hprime.two_le
    exact ⟨hodd, by omega⟩
  · intro p hp hodd hsq
    exact divisorList_spec.mpr ⟨hp, hodd, (Nat.le_sqrt.2 hsq).trans hroot⟩
  · omega
  · omega
  · intro j hj
    omega

noncomputable def intervalCount (a width logLen root : ℕ) : ℕ :=
  swarK (2 ^ logLen) logLen (intervalPrimeBits a width root) 0 &&& (2 ^ (2 ^ logLen) - 1)

noncomputable def countFromMask (a width logLen root raw : ℕ) : ℕ :=
  let bits := primeBitsOf (a + 1) (width / 2) (a + width) (a + width) (primeListOf root raw) []
  swarK (2 ^ logLen) logLen bits 0 &&& (2 ^ (2 ^ logLen) - 1)

theorem countFromMask_eq (a width logLen root raw : ℕ) (h : smallPrimeBits root = raw) :
    countFromMask a width logLen root raw = intervalCount a width logLen root := by
  rw [← h]
  rfl

theorem intervalCount_spec (a width logLen root : ℕ) (ha : 2 ≤ a) (ha_even : a % 2 = 0)
    (hroot : (a + width).sqrt ≤ root)
    (hw_even : width % 2 = 0) (hwidth : width / 2 ≤ 2 ^ logLen) :
    intervalCount a width logLen root = ((Ioc a (a + width)).filter Nat.Prime).card := by
  have hcount := swarK_block (2 ^ logLen) (intervalPrimeBits a width root) logLen 0 (by simp)
  simp only [Nat.mul_zero, Nat.shiftRight_zero] at hcount
  unfold intervalCount
  rw [hcount]
  unfold cnt
  simp only [zero_add]
  calc
    _ = ∑ i ∈ Finset.range (2 ^ logLen), if i < width / 2 ∧ (a + 1 + 2 * i).Prime then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i < width / 2 ∧ (a + 1 + 2 * i).Prime
      · simp [h, (intervalPrimeBits_spec a width root i ha ha_even hroot).2 h]
      · have hh := not_congr (intervalPrimeBits_spec a width root i ha ha_even hroot)
        simp [h, Bool.eq_false_iff.mpr (hh.mpr h)]
    _ = _ := by
      rw [Finset.sum_boole]
      refine Finset.card_bij (fun i _ => a + 1 + 2 * i) ?_ ?_ ?_
      · intro i hi
        have h := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, h.2⟩
      · intro i _ j _ h
        omega
      · intro p hp
        have ⟨hmem, hprime⟩ := Finset.mem_filter.mp hp
        have ⟨hla, hhi⟩ := Finset.mem_Ioc.mp hmem
        have hodd := (hprime.mod_two_eq_one_iff_ne_two).2 (by omega)
        let i := (p - a - 1) / 2
        have heq : a + 1 + 2 * i = p := by dsimp [i]; omega
        have hi : i < width / 2 := by omega
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hi.trans_le hwidth),
          hi, heq.symm ▸ hprime⟩, heq⟩

end VerifiedPrimeCount
